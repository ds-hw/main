#include <sstream>
#include <iostream>
#include <random>
#include <string>
#include <cstdint>
#include <utility>
#include <limits>
#include <algorithm>

template <typename T>
struct vector {
    T* arr=nullptr;
    size_t siz=0,cap=0;
    vector() = default;
    ~vector(){
        delete[] arr;
    }
    vector(vector&& o): arr(o.arr),siz(o.siz),cap(o.cap){
        o.arr=nullptr;
        o.siz=o.cap=0;
    }
    vector& operator=(vector&& o) {
        if(this==&o) return *this;
        delete[] arr;
        arr=o.arr;
        siz=o.siz;
        cap=o.cap;
        o.arr=nullptr;
        o.siz=o.cap=0;
        return *this;
    }
    T& operator[](size_t i){
        return arr[i];
    }
    void extend(size_t n){
        if(n<=cap) return;
        T* na=new T[n];
        for(size_t i=0;i<siz;i++) na[i]=std::move(arr[i]);
        delete[] arr;
        arr=na;
        cap=n;
    }
    void resize(size_t n){
        if(n>cap) extend(n*2);
        for(size_t i=siz;i<n;i++) arr[i]=T{};
        siz=n;
    }
    void resize(size_t n,const T& v){
        if(n>cap) extend(n*2);
        for(size_t i=siz;i<n;i++) arr[i]=v;
        siz=n;
    }
    void assign(size_t n,const T& v={}){
        if(n>cap) extend(n*2);
        siz=n;
        for(size_t i=0;i<siz;i++) arr[i]=v;
    }
    void clear(){
        siz=0;
    }
    void push_back(T&& v){
        if(siz+1>cap) extend((siz+1)*2);
        arr[siz++]=std::move(v);
    }
    void push_back(const T& v){
        if(siz+1>cap) extend((siz+1)*2);
        arr[siz++]=v;
    }
    void erase(size_t pos){
        if(pos>=siz) return;
        siz--;
        for(size_t i=pos;i<siz;i++) arr[i]=std::move(arr[i+1]);
    }
};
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
vector<vector<path>> adj;
vector<vector<long long>> dis;
vector<vector<size_t>> pre;
vector<bool> enabled;

struct  building
{
    size_t id;
    std::string name;
    std::string info;
};

std::vector<building> buildings;
//加入前驱 
void dij(size_t s){
	if(pre.siz<buildings.size()) {
        pre.resize(buildings.size());
    }
	pre[s].assign(buildings.size(),no_pre);
    dis[s].assign(buildings.size(),inf);
    heap<std::pair<long long,size_t>> pq;
    dis[s][s]=0;
    pq.insert({0,s});
    while (!pq.empty()) {
        auto [d,u]=pq.top();
        pq.pop();
        if (d>dis[s][u]) continue;
        for(size_t i=0;i<adj[u].siz;i++){
            auto [v,w]=adj[u][i];
            if(!enabled[v]) continue;
            if(d+w>=dis[s][v]) continue;
            dis[s][v]=d+w;
            pre[s][v]=u;
            pq.insert({dis[s][v],v});
        }
    }
}
void dij(){
    for(size_t i=0;i<adj.siz;i++) if(enabled[i]) dij(i);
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
    vector<node> tr{};
    treap(){
        tr.push_back({});
    }
    size_t create(K k,T v){
        tr.push_back({rnd(),0,0,k,v});
        return tr.siz-1;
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

using strh = std::pair<long long, long long>;
treap<strh, size_t> id_map;

void addBuilding(std::string name, std::string info)
{
    size_t id = buildings.size();
    buildings.push_back({ id,name,info });
    adj.push_back({});
    enabled.push_back(true);

    for(size_t i=0;i<dis.siz;i++) {
        dis[i].push_back(inf);
    }

    vector<long long> row;
    row.assign(id+1,inf);
    row[id]=0;
    dis.push_back(std::move(row));

    id_map[strhash::get_hash(name)] = id;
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
    if (w<=0||w>=inf)
    {
        std::cout<<"道路长度要合理"<<std::endl;
        return;
    }
    for(size_t i=0;i<adj[u].siz;i++){
        auto& p=adj[u][i];
        if (p.v==v && p.w==w)
        {
            std::cout<<"该道路已存在"<<std::endl;
            return;
        }
    }//两个建筑物之间只能有一条道路

    adj[u].push_back({v,w});
    adj[v].push_back({u,w});
    // std::cout<<"道路添加成功"<<std::endl;;
}

void deletePath(size_t u,size_t v,long long w)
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

    for (size_t i=0;i<adj[u].siz;i++)
    {
        if (adj[u][i].v==v && adj[u][i].w==w)
        {
            adj[u].erase(i);
            found=true;
            break;
        }
    }

    if (!found)
    {
        std::cout<<"道路不存在"<<std::endl;
        return;
    }
    for (size_t i=0;i<adj[v].siz;i++)
    {
        if (adj[v][i].v==u && adj[v][i].w==w)
        {
            adj[v].erase(i);
            break;
        }
    }
    std::cout<<"道路删除成功"<<std::endl;
}

void modifyBuilding(size_t id,std::string name,std::string info)
{
    if (name.empty())
    {
        std::cout<<"建筑物名称不能为空"<<std::endl;
        return;
    }//空名称检测
    for (size_t i=0;i<buildings.size();i++)
    {
        if (i!=id && buildings[i].name==name)
        {
            std::cout<<"该建筑物名称已存在"<<std::endl;
            return;
        }
    }//重名检测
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
	vector<size_t> path_node;
	for(size_t cur = t; cur != no_pre; cur = pre[s][cur]){
		path_node.push_back(cur);
		if(cur == s) break;
	}
	std::cout<<"推荐路线：";
	for(size_t i = path_node.siz; i>0; i--){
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
using command_func = result(std::istringstream &);

bool resolve_id(std::string& tok, size_t& out_id);
result run_add_building(std::istringstream& args) {
    std::string name, info;
    if (!(args >> name)) return { false, "invalid args." };
    std::getline(args >> std::ws, info);
    if (info.empty()) return { false, "invalid args." };
    strh h = strhash::get_hash(name);
    if (id_map.contains(h)) return { false, "this build already exists." };
    addBuilding(name, info);
    return { true, "accepted." };
}

result run_print_path(std::istringstream& args) {
    std::string b1, b2;
    if (!(args >> b1 >> b2)) return { false, "usage: print-path from to" };
    size_t u = 0, v = 0;
    if (!resolve_id(b1, u) || !resolve_id(b2, v)) return { false, "building not found." };
    if (!enabled[u] || !enabled[v]) return { false, "building is deleted." };
    querypath(u, v);
    std::cout << '\n';
    if (dis[u][v] >= inf) return { false, "no reachable path." };
    return { true, "accepted." };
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
bool resolve_id(std::string& tok, size_t& out_id) {
    if (tok.empty())
        return false;
    if (id_map.contains(strhash::get_hash(tok))) {
        out_id = id_map[strhash::get_hash(tok)];
        return true;
    }
    for (char c : tok)
        if (c < '0' || c > '9') return false;
    try {
        if (std::stoull(tok) < buildings.size()) {
            out_id = std::stoull(tok);
            return true;
        }
    }
    catch (...) {
        return false;
    }
    return false;
}
void printOneBuilding(size_t id, bool with_paths = false) {
    const auto& b = buildings[id];
    std::cout << "代号: " << b.id
        << " | 名称: " << b.name << (enabled[id] ? "" : " [已删除]")
        << " | 简介: " << b.info;
    if (with_paths) {
        std::cout << " | 直连道路: ";
        bool has_edge = false;
        for (size_t i=0;i<adj[id].siz;i++) {
            const auto& p = adj[id][i];
            if (!enabled[p.v]) continue;
            if (has_edge) std::cout << "，";
            std::cout << buildings[p.v].name << "(" << p.w << "米)";
            has_edge = true;
        }
        if (!has_edge) std::cout << "无";
    }
    std::cout << '\n';
}
void showBuildings(bool show_deleted = false, bool with_paths = false) {
    std::cout << "=== 校园建筑一览（代号 / 名称 / 简介）===\n";
    size_t count = 0;
    for (const auto& b : buildings) {
        if (!enabled[b.id] && !show_deleted) continue;
        printOneBuilding(b.id, with_paths);
        count++;
    }
    if (count == 0) std::cout << "(暂无建筑)\n";
    std::cout << "==========================================\n";
}
result run_show_buildings(std::istringstream& args) {
    std::string opt;
    if (!(args >> opt)) {
        showBuildings(false, false);
        return { true, "accepted." };
    }
    if (opt == "all") {
        showBuildings(true, false);
        return { true, "accepted." };
    }
    size_t id = 0;
    if (!resolve_id(opt, id)) return { false, "building not found." };
    printOneBuilding(id, true);
    return { true, "accepted." };
}
result run_delete_building(std::istringstream& args) {
    std::string tok;
    if (!(args >> tok)) return { false, "usage: delete-building id_or_name" };
    size_t id = 0;
    if (!resolve_id(tok, id)) return { false, "building not found." };
    if (!enabled[id]) return { false, "building already deleted." };
    deleteBuilding(id);
    return { true, "accepted." };
}
result run_restore_building(std::istringstream& args) {
    std::string tok;
    if (!(args >> tok)) return { false, "usage: restore-building id_or_name" };
    size_t id = 0;
    if (!resolve_id(tok, id)) return { false, "building not found." };
    if (enabled[id]) return { false, "building is not deleted." };
    restoreBuilding(id);
    return { true, "accepted." };
}
result run_modify_building(std::istringstream& args) {
    std::string tok, new_name, new_info;
    if (!(args >> tok >> new_name)) return { false, "usage: modify-building id_or_name new_name new_info" };
    std::getline(args >> std::ws, new_info);
    if (new_info.empty()) return { false, "usage: modify-building id_or_name new_name new_info" };
    size_t id = 0;
    if (!resolve_id(tok, id)) return { false, "building not found." };
    if (!enabled[id]) return { false, "building is deleted." };
    strh old_h = strhash::get_hash(buildings[id].name);
    strh new_h = strhash::get_hash(new_name);
    if (old_h != new_h && id_map.contains(new_h)) return { false, "new building name already exists." };
    modifyBuilding(id, new_name, new_info);
    if (old_h != new_h) {
        id_map.erase(old_h);
        id_map[new_h] = id;
    }
    return { true, "accepted." };
}
void init(){
    addBuilding("图书馆", "校园地标，七层建筑，是国内高校中大气科学类文献馆藏最完备的图书馆之一。");
    addBuilding("气象楼", "学校标志性建筑，楼顶“明珠”为C波段双偏振多普勒雷达，是大气学科科研中心。");
    addBuilding("文德楼", "校内最大教学楼，建筑面积约4.6万平方米，曾获“扬子杯”优质工程奖。");        
    addBuilding("明德楼", "公共课教学核心场所，2001年建成，楼名取自《礼记·大学》“在明明德”。");     
    addBuilding("临江楼", "校内单体体量最大的综合性学科楼，主楼19层，集办公、教学与科研于一体。");    
    addBuilding("长望塔", "以首任中央气象局局长涂长望命名，多普勒雷达天线塔，矗立翠林之间。");       
    addBuilding("藕舫园", "取竺可桢先生之字命名，九曲长廊、亭台奇石，尽显江南园林的雅韵。");         
    addBuilding("见山园", "中国雕塑院创作基地，依龙王山而建，外形呈“山”字，陈列吴为山雕塑。");       
    addBuilding("东大门", "盘龙九柱，气贯长虹，是校园标志性地标，也是万千学子逐梦启航的起点。");    
    addBuilding("尚贤楼", "与明德楼相望，楼前立竺可桢雕像，见证学校发展与学子奋斗的岁月。");

    addPath(0, 1, 300);
    addPath(0, 2, 250);
    addPath(0, 7, 200);
    addPath(1, 2, 180);
    addPath(1, 3, 220);
    addPath(2, 4, 320);
    addPath(3, 4, 200);
    addPath(3, 5, 350);
    addPath(4, 8, 280);
    addPath(4, 9, 400);
    addPath(5, 6, 150);
    addPath(6, 8, 260);
    addPath(7, 9, 300);
    dij();

    reg.push_back({ strhash::get_hash("help"),{ "help","print help message",run_help } });
    reg.push_back({ strhash::get_hash("print-path"),{ "print-path","print path between buildings",run_print_path } });
    reg.push_back({ strhash::get_hash("add-building"),{ "add-building","add a building to the map",run_add_building } });
    reg.push_back({ strhash::get_hash("show-buildings"),{ "show-buildings", "show id/name/info", run_show_buildings } });
    reg.push_back({ strhash::get_hash("delete-building"),{ "delete-building", "delete a building", run_delete_building } });
    reg.push_back({ strhash::get_hash("restore-building"),{ "restore-building", "restore a building", run_restore_building } });
    reg.push_back({ strhash::get_hash("modify-building"),{ "modify-building", "modify a building", run_modify_building } });

    std::ranges::sort(reg, {}, &std::pair<strh, command>::first);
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

void menu(){
    std::string choice, line;
    while(true){
        std::cout << "\n校园地图\n"
                  << "1. 查看建筑    2. 添加建筑    3. 修改建筑\n"
                  << "4. 删除建筑    5. 恢复建筑    6. 添加道路\n"
                  << "7. 删除道路    8. 最短路径    0. 退出\n"
                  << "请选择：";
        if(!std::getline(std::cin, choice) || choice=="0") return;
        if(choice=="1"){
            showBuildings(true, true);
            continue;
        }

        if(choice=="2") std::cout << "输入名称 简介：";
        else if(choice=="3") std::cout << "输入编号 新名称 新简介：";
        else if(choice=="4" || choice=="5") std::cout << "输入建筑编号：";
        else if(choice=="6" || choice=="7") std::cout << "输入起点编号 终点编号 长度(米)：";
        else if(choice=="8") std::cout << "输入起点编号 终点编号：";
        else {
            std::cout << "请输入 0 到 8 的数字。\n";
            continue;
        }

        if(!std::getline(std::cin, line)) return;
        std::istringstream args(line);
        result r;
        if(choice=="6" || choice=="7"){
            size_t u, v;
            long long w;
            std::string extra;
            if(!(args >> u >> v >> w) || args >> extra){
                std::cout << "格式错误，例如 0 1 300\n";
                continue;
            }
            if(choice=="6"){
                size_t count = u<adj.siz ? adj[u].siz : 0;
                addPath(u,v,w);
                if(u<adj.siz && adj[u].siz>count) std::cout << "道路添加成功\n";
            }else deletePath(u,v,w);
            continue;
        }
        if(choice=="2") r=run_add_building(args);
        if(choice=="3") r=run_modify_building(args);
        if(choice=="4") r=run_delete_building(args);
        if(choice=="5") r=run_restore_building(args);
        if(choice=="8") r=run_print_path(args);
        if(!r.first) std::cout << "操作失败：" << r.second << '\n';
        else if(choice=="2") std::cout << "添加成功，编号为 " << buildings.size()-1 << '\n';
    }
}

signed main(){
    init();
    menu();
}
