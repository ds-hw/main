#include <vector>
#include <sstream>
#include <iostream>
#include <random>
#include <string>
#include <cstdint>
#include <utility>
#include <limits>
#include <algorithm>

constexpr long long inf = std::numeric_limits<long long>::max()/2;
constexpr size_t no_pre = std::numeric_limits<size_t>::max();
template <typename T>
struct heap {
    struct node {
        size_t ls=0,rs=0;
        T v{};
        int dist=0;
    };
    size_t rt=0;
    std::vector<node> tr{{}};
    size_t create(T v){
        node n={0,0,v,1};
        tr.push_back(n);
        return tr.size()-1;
    }
    size_t merge(size_t x,size_t y){
        if(!x||!y) return x|y;
        if(tr[x].v>tr[y].v) std::swap(x,y);
        tr[x].rs=merge(tr[x].rs,y);
        if(tr[tr[x].ls].dist<tr[tr[x].rs].dist) std::swap(tr[x].ls,tr[x].rs);
        tr[x].dist=tr[tr[x].rs].dist+1;
        return x;
    }
    T top(){
        return tr[rt].v;
    }
   void pop(){
        rt=merge(tr[rt].ls,tr[rt].rs);
    }
    void insert(T v){
        rt=merge(rt,create(v));
    }
    bool empty(){
        return rt==0;
    }
};
struct path {
    size_t v;
    long long w;
};
std::vector<std::vector<path>> adj;
std::vector<std::vector<long long>> dis;
std::vector<std::vector<size_t>> pre;
std::vector<bool> enabled;

struct  building
{
    size_t id;
    std::string name;
    std::string info;
};

std::vector<building> buildings;
//加入前驱 
void dij(size_t s){
	if(pre.size()<buildings.size())
		pre.resize(buildings.size());
	pre[s].assign(buildings.size(),no_pre);
    std::ranges::fill(dis[s],inf);
    heap<std::pair<long long,size_t>> pq;
    dis[s][s]=0;
    pq.insert({0,s});
    while (!pq.empty()) {
        auto [d,u]=pq.top();
        pq.pop();
        if (d>dis[s][u]) continue;
        for(auto [v,w]:adj[u]){
            if(!enabled[v]) continue;
            if(d+w>=dis[s][v]) continue;
            dis[s][v]=d+w;
            pre[s][v]=u;
            pq.insert({dis[s][v],v});
        }
    }
}
void dij(){
    for(size_t i=0;i<adj.size();i++) if(enabled[i]) dij(i);
}

namespace strhash {
    using i32=int;
    using i64=long long;
    using namespace std;

    constexpr i64 mod1=1e9+7;
    constexpr i64 base1=131;
    constexpr i64 mod2=1e9+9;
    constexpr i64 base2=1331;

    pair<i64,i64> get_hash(const string &s){
        i64 h1=0,h2=0;
        i64 b1=1,b2=1;
        for(char c:s){
            h1=(h1+b1*((c+mod1)%mod1)%mod1)%mod1;
            h2=(h2+b2*((c+mod2)%mod2)%mod2)%mod2;
            b1=b1*base1%mod1;
            b2=b2*base2%mod2;
        }
        return {h1,h2};
    }
}
std::random_device rd;
std::mt19937 rnd(rd());
template <typename K,typename T>
struct treap {
    static constexpr size_t npos=0;
    struct node {
        uint64_t pri=0;
        size_t ls=0,rs=0;
        K k{};
        T v{};
    };
    size_t rt=0;
    std::vector<node> tr{{}};
    size_t create(K k,T v){
        tr.push_back({rnd(),0,0,k,v});
        return tr.size()-1;
    }
    void pull(size_t u){
        // nothing needs pull. XD
    }
    void split(size_t u,K k,size_t &x,size_t &y){
        if(!u) { x=y=0; return; }
        if(tr[u].k<=k){
            x=u;
            split(tr[u].rs,k,tr[x].rs,y);
        } else {
            y=u;
            split(tr[u].ls,k,x,tr[y].ls);
        }
        pull(u);
    }
    void split_lt(size_t u, const K& k, size_t& x, size_t& y) {
        if (!u) { x=y=0; return; }
        if (tr[u].k<k) {
            x=u;
            split_lt(tr[u].rs,k,tr[x].rs,y);
        } else {
            y=u;
            split_lt(tr[u].ls,k,x,tr[y].ls);
        }
        pull(u);
    }
    size_t merge(size_t x,size_t y){
        if(!x||!y) return x|y;
        if(tr[x].pri<tr[y].pri){
            tr[x].rs=merge(tr[x].rs,y);
            pull(x);
            return x;
        }
        tr[y].ls=merge(x,tr[y].ls);
        pull(y);
        return y;
    }
    size_t find(K k){
        size_t u=rt;
        while(u){
            if(k<tr[u].k) u=tr[u].ls;
            else if(k>tr[u].k) u=tr[u].rs;
            else return u;
        }
        return npos;
    }
    bool contains(const K &k){
        return find(k)!=npos;
    }
    void insert(const K &k,T v){
        size_t idx=find(k);
        if(idx!=npos) {
            tr[idx].v=std::move(v);
            return;
        }
        size_t x=0,y=0;
        split(rt,k,x,y);
        rt=merge(merge(x,create(k,std::move(v))),y);
    }
    void erase(const K &k){
        size_t x=0,y=0,z=0;
        split_lt(rt,k,x,y);
        split(y,k,y,z);
        y=merge(tr[y].ls,tr[y].rs);
        rt=merge(x,merge(y,z));
    }
    T& operator[](const K &k){
        size_t idx=find(k);
        if (idx==npos) {
            size_t x=0, y=0;
            split(rt,k,x,y);
            idx=create(k,T{});
            rt=merge(merge(x,idx),y);
        }
        return tr[idx].v;
    }
};
void addBuilding(std::string name ,std::string info)
{
    size_t id=buildings.size();
    buildings.push_back({id,name,info});
    adj.emplace_back();
    enabled.push_back(true);

    for (auto& row:dis)
    {
        row.push_back(inf);
    }

    dis.emplace_back(id+1,inf);

}

void deleteBuilding(size_t id)
{
    if (id>=buildings.size())
    {
        std::cout<<"建筑 "<<id<<" 编号不存在"<<std::endl;
        return;
    }
    if (!enabled[id])
    {
        std::cout<<"建筑 "<<id<<" 已经被删除了"<<std::endl;
        return;
    }
    enabled[id]=false;
    std::cout<<"建筑"<<id<<"删除成功"<<std::endl;
}


void restoreBuilding(size_t id)
{
    if (id>=buildings.size())
    {
        std::cout << "建筑 " << id << " 编号不存在" << std::endl;
        return;
    }
    if (enabled[id])
    {
        std::cout<<"建筑 "<<id<<" 未被删除"<<std::endl;
        return;
    }
    enabled[id]=true;
    std::cout<<"建筑"<<id<<"恢复成功"<<std::endl;
}

void addPath(size_t u,size_t v,long long w)
{
    if (u>=buildings.size()||v>=buildings.size())
    {
        std::cout<<"编号不在范围内，请先添加建筑"<<std::endl;
        return;
    }
    if (!enabled[u]||!enabled[v])
    {
        std::cout<<"有建筑物被删除，请重新选择"<<std::endl;
        return;
    }
    if (u==v)
    {
        std::cout<<"起点和终点不能相同"<<std::endl;
        return;
    }
    if (w<=0)
    {
        std::cout<<"道路长度一定要有长度"<<std::endl;
        return;
    }

    for (const auto& p:adj[u])
    {
        if (p.v==v)
        {
            std::cout<<"该道路已存在"<<std::endl;
            return;
        }
    }//两个建筑物之间只能有一条道路

    adj[u].push_back({v,w});
    adj[v].push_back({u,w});
    std::cout<<"道路添加成功"<<std::endl;;
}

void deletePath(size_t u,size_t v)
{
    if (u>=buildings.size()||v>=buildings.size())
    {
        std::cout<<"编号不在范围内"<<std::endl;
        return;
    }
    if (!enabled[u]||!enabled[v])
    {
        std::cout<<"建筑物已被删除"<<std::endl;
        return;
    }
    if (u==v)
    {
        std::cout<<"起点和终点不能相同"<<std::endl;
        return;
    }
    bool found=false;

    for (size_t i=0;i<adj[u].size();i++)
    {
        if (adj[u][i].v==v)
        {
            adj[u].erase(adj[u].begin()+i);
            found=true;
            break;
        }
    }

    if (!found)
    {
        std::cout<<"道路不存在"<<std::endl;
        return;
    }
    for (size_t i=0;i<adj[v].size();i++)
    {
        if (adj[v][i].v==u)
        {
            adj[v].erase(adj[v].begin()+i);
            break;
        }
    }
    std::cout<<"道路删除成功"<<std::endl;
}

//待完善
void modifyBuilding(size_t id,std::string name,std::string info)
{
    if (id>=buildings.size())
    {
        std::cout<<"建筑 "<<id<<" 编号不存在"<<std::endl;
        return;
    }
    if (!enabled[id])
    {
        std::cout<<"建筑 "<<id<<" 已经被删除了"<<std::endl;
        return;
    }
    buildings[id].name=name;
    buildings[id].info=info;

    std::cout<<"建筑物信息修改成功！"<<std::endl;

}

void printpath(size_t s, size_t t){
	std::vector<size_t> path_node;
	for(size_t cur = t; cur != no_pre; cur = pre[s][cur]){
		path_node.push_back(cur);
		if(cur == s) break;
	}
	std::cout<<"推荐路线：";
	for(size_t i = path_node.size(); i>0; i--){
		size_t j = path_node[i-1];
		std::cout << buildings[j].name;
		if(i>1)
		std::cout <<" -> ";
	}
}

void querypath(size_t s, size_t t){
	if(s>=buildings.size() || t>=buildings.size()){
		std::cout<<"建筑编号不存在！重新输入"; 
		return; 
	}
	if(!enabled[s] || !enabled[t]){
		std::cout<<"起点或终点已删除！重新输入";
		return;
	}
	
	dij(s);
	
	if(dis[s][t]>=inf){
		std::cout << buildings[s].name <<" -> "<< buildings[t].name << " 不存在可达路径 ";
		return;
	}
	
	std::cout << buildings[s].name << " -> " << buildings[t].name << " 的最短路径为：" << dis[s][t] << " 米\n";
	printpath(s,t);
}

using result=std::pair<bool,std::string>;
using strh = std::pair<long long,long long>;
using command_func = result(std::istringstream &);

treap<strh,size_t> id_map;
result run_add_building(std::istringstream &args){
    std::string name,info;
    if(!(args>>name>>info)) return {false,"invalid args."};
    strh h=strhash::get_hash(name);
    if(id_map.contains(h)) return {false, "this build already exists."};
    size_t tot=buildings.size();
    addBuilding(name,info);
    id_map[h]=tot;
    return {true,"accepted."};
}
result run_print_path(std::istringstream &args){
    std::string b1,b2;
    if(!(args>>b1>>b2)) return {false, "invalid args."};
    if(!id_map.contains(strhash::get_hash(b1)) || !id_map.contains(strhash::get_hash(b2))) return {false, "cannot find building"};
    querypath(id_map[strhash::get_hash(b1)], id_map[strhash::get_hash(b2)]);
    printpath(id_map[strhash::get_hash(b1)], id_map[strhash::get_hash(b2)]);
    return {true,"accepted"};
}
struct command {
    std::string name{};
    std::string description{};
    command_func *func=nullptr;
};
std::vector<std::pair<strh,command>> reg;
result run_help(std::istringstream &args) {
    for (auto [_,c]:reg) {
        std::cout<<c.name<<": "<<c.description<<std::endl;
    }
    return {true, "accepted"};
}
command get_cmd(std::string name) {
    strh ha=strhash::get_hash(name);
    auto it=std::ranges::lower_bound(reg,ha,{},&std::pair<strh,command>::first);
    if (it!=reg.end()&&it->first==ha) {
        return it->second;
    }
    return {};
}
void init(){
    reg.push_back({strhash::get_hash("help"),{"help","print help message",run_help}});
    reg.push_back({strhash::get_hash("print-path"),{"print-path","print path between buildings",run_print_path}});
    reg.push_back({strhash::get_hash("add-building"),{"add-building","add a building to the map",run_add_building}});
    std::ranges::sort(reg,{},&std::pair<strh,command>::first);
}
void run_command(const command &cmd,std::istringstream &args){
    if(cmd.func==nullptr) {
        std::cout<<"\033[31m"<<"Unkown command.\n"<<"\033[0m";
        return;
    }
    auto [ok,desc]=cmd.func(args);
    if(ok) 
        std::cout<<"\033[32m"<<"Success: "<<desc<<'\n'<<"\033[0m";
    else 
        std::cout<<"\033[31m"<<"Failed: "<<desc<<'\n'<<"\033[0m";
}
void lower_case(std::string &s){
    for(char &c:s) if('A'<=c&&c<='Z') c=(c-'A'+'a');
}
void repl(){
    std::string line;
    while(std::cout<<"$ "&&std::getline(std::cin,line)){
        std::istringstream iss(line);
        std::string name;
        if(!(iss>>name)) continue;
        lower_case(name);
        if(name=="quit"||name=="exit") break;
        run_command(get_cmd(name),iss);
    }
}

signed main(){
    init();
    repl();
}
