import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step98088 : Forces 13 101 10 [6,1,0,0,8,0,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step98089 : Forces 13 101 10 [6,1,9,0,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x32ca64a0e44731458a41852082102),(1,p 0xba689083873182108),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step164102 : Forces 13 101 11 [6,1,0,9,8,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step164103 : Forces 13 101 11 [6,1,10,9,8,0,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step164104 : Forces 13 101 11 [6,1,0,9,8,10,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(296,p 0x19659310712830941442083c718830c2),(74,p 0x19659310712830941442082c518828c2),(741,p 0x6594c941c420c24418820c2),(370,p 0x194d121070e18c4)] ?_
  decide +kernel

theorem step251034 : Forces 13 101 12 [6,1,0,9,8,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step251035 : Forces 13 101 12 [6,1,11,9,8,0,4,10,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step251036 : Forces 13 101 12 [6,1,0,9,8,11,4,10,0,0,3,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251037 : Forces 13 101 12 [6,1,0,9,8,0,4,10,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251038 : Forces 13 101 12 [6,1,0,9,8,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164105 : Forces 13 101 11 [6,1,0,9,8,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step251034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251035⟩, True.intro⟩, True.intro⟩, step251036⟩, True.intro⟩, True.intro⟩, step251037⟩, step251038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251039 : Forces 13 101 12 [6,1,0,9,8,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step251040 : Forces 13 101 12 [6,1,11,9,8,0,4,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step251041 : Forces 13 101 12 [6,1,0,9,8,11,4,0,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x3262924c941c420c24418818c2)] ?_
  decide +kernel

theorem step251042 : Forces 13 101 12 [6,1,0,9,8,0,4,11,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251043 : Forces 13 101 12 [6,1,0,9,8,0,4,0,10,11,3,2] [] Required := by
  refine priced 33 [(1,p 0x32620e4c831439882c518828c2),(4,p 0x264a0e447314318824418820c2)] ?_
  decide +kernel

theorem step164106 : Forces 13 101 11 [6,1,0,9,8,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step251039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251040⟩, True.intro⟩, True.intro⟩, step251041⟩, True.intro⟩, step251042⟩, True.intro⟩, step251043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251044 : Forces 13 101 12 [6,1,0,9,8,0,4,0,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step251045 : Forces 13 101 12 [6,1,11,9,8,0,4,0,0,10,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c83143988),(1,p 0xca64a0e4473143188),(1,p 0x4d321071e318a)] ?_
  decide +kernel

theorem step251046 : Forces 13 101 12 [6,1,0,9,8,11,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step251047 : Forces 13 101 12 [6,1,0,9,8,0,4,11,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step251048 : Forces 13 101 12 [6,1,0,9,8,0,4,0,11,10,3,2] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c7314318824418818c2)] ?_
  decide +kernel

theorem step164107 : Forces 13 101 11 [6,1,0,9,8,0,4,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step251044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251045⟩, True.intro⟩, True.intro⟩, step251046⟩, True.intro⟩, step251047⟩, step251048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98090 : Forces 13 101 10 [6,1,0,9,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step164102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164103⟩, True.intro⟩, True.intro⟩, step164104⟩, True.intro⟩, step164105⟩, step164106⟩, step164107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164108 : Forces 13 101 11 [6,1,0,0,8,9,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step164109 : Forces 13 101 11 [6,1,10,0,8,9,4,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step164110 : Forces 13 101 11 [6,1,0,10,8,9,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(296,p 0x19659310712830941442083c718830c2),(74,p 0x19659310712830941442082c518828c2),(741,p 0x6594c941c420c24418820c2),(370,p 0x194d121070e18c4)] ?_
  decide +kernel

theorem step164111 : Forces 13 101 11 [6,1,0,0,8,9,4,10,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step251049 : Forces 13 101 12 [6,1,0,0,8,9,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251050 : Forces 13 101 12 [6,1,11,0,8,9,4,0,10,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0xc98a493250712830841478a41852082102),(476,p 0x64c524992838841868841842082102),(1429,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step251051 : Forces 13 101 12 [6,1,0,11,8,9,4,0,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x3262924c941c420c24418818c2)] ?_
  decide +kernel

theorem step251052 : Forces 13 101 12 [6,1,0,0,8,9,4,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step251053 : Forces 13 101 12 [6,1,0,0,8,9,4,0,10,11,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step164112 : Forces 13 101 11 [6,1,0,0,8,9,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step251049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251050⟩, step251051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251052⟩, True.intro⟩, step251053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164113 : Forces 13 101 11 [6,1,0,0,8,9,4,0,0,10,3,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step98091 : Forces 13 101 10 [6,1,0,0,8,9,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step164108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164109⟩, step164110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164111⟩, step164112⟩, step164113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164114 : Forces 13 101 11 [6,1,0,0,8,0,4,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347810 : Forces 13 101 13 [6,1,10,0,8,0,4,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step347811 : Forces 13 101 13 [6,1,10,12,8,0,4,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step347812 : Forces 13 101 13 [6,1,10,0,8,12,4,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step431747 : Forces 13 101 15 [6,1,10,0,8,0,4,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step431748 : Forces 13 101 15 [6,1,10,14,8,0,4,9,12,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step431749 : Forces 13 101 15 [6,1,10,0,8,14,4,9,12,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x3252922c420c2104)] ?_
  decide +kernel

theorem step431750 : Forces 13 101 15 [6,1,10,0,8,0,4,9,12,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step403193 : Forces 13 101 14 [6,1,10,0,8,0,4,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step431747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431748⟩, True.intro⟩, step431749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347813 : Forces 13 101 13 [6,1,10,0,8,0,4,9,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step403193
  decide +kernel

theorem step347814 : Forces 13 101 13 [6,1,10,0,8,0,4,9,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step251054 : Forces 13 101 12 [6,1,10,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step347810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347811⟩, True.intro⟩, step347812⟩, True.intro⟩, True.intro⟩, step347813⟩, step347814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164115 : Forces 13 101 11 [6,1,10,0,8,0,4,9,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step251054
  decide +kernel

theorem step251055 : Forces 13 101 12 [6,1,0,10,8,0,4,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step251056 : Forces 13 101 12 [6,1,11,10,8,0,4,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step251057 : Forces 13 101 12 [6,1,0,10,8,11,4,9,0,0,3,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251058 : Forces 13 101 12 [6,1,0,10,8,0,4,9,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251059 : Forces 13 101 12 [6,1,0,10,8,0,4,9,0,11,3,2] [] Required := by
  refine priced 10003 [(333,p 0x64c4a0624e4c8314418834618828c2),(334,p 0x64c4a0624e44831439882c518828c2),(1666,p 0x4a521cc60e18c4)] ?_
  decide +kernel

theorem step164116 : Forces 13 101 11 [6,1,0,10,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step251055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251056⟩, True.intro⟩, True.intro⟩, step251057⟩, True.intro⟩, True.intro⟩, step251058⟩, step251059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164117 : Forces 13 101 11 [6,1,0,0,8,10,4,9,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164118 : Forces 13 101 11 [6,1,0,0,8,0,4,9,10,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x19314918a40c51c992629134618828c2),(625,p 0x19314918a40c51c992628f2c518828c2),(1042,p 0x631848e18c4)] ?_
  decide +kernel

theorem step164119 : Forces 13 101 11 [6,1,0,0,8,0,4,9,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step98092 : Forces 13 101 10 [6,1,0,0,8,0,4,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step164114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164115⟩, step164116⟩, True.intro⟩, step164117⟩, True.intro⟩, True.intro⟩, step164118⟩, step164119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164120 : Forces 13 101 11 [6,1,0,0,8,0,4,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347815 : Forces 13 101 13 [6,1,10,0,8,0,4,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347816 : Forces 13 101 13 [6,1,10,12,8,0,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step403194 : Forces 13 101 14 [6,1,10,0,8,12,4,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step403195 : Forces 13 101 14 [6,1,10,13,8,12,4,0,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step403196 : Forces 13 101 14 [6,1,10,0,8,12,4,13,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step403197 : Forces 13 101 14 [6,1,10,0,8,12,4,0,9,13,3,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step347817 : Forces 13 101 13 [6,1,10,0,8,12,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step403194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403196⟩, True.intro⟩, step403197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403198 : Forces 13 101 14 [6,1,10,0,8,0,4,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403199 : Forces 13 101 14 [6,1,10,13,8,0,4,12,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step403200 : Forces 13 101 14 [6,1,10,0,8,13,4,12,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step403201 : Forces 13 101 14 [6,1,10,0,8,0,4,12,9,13,3,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step347818 : Forces 13 101 13 [6,1,10,0,8,0,4,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step403198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403199⟩, True.intro⟩, step403200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347819 : Forces 13 101 13 [6,1,10,0,8,0,4,0,9,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step251060 : Forces 13 101 12 [6,1,10,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step347815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347816⟩, True.intro⟩, step347817⟩, True.intro⟩, step347818⟩, True.intro⟩, step347819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164121 : Forces 13 101 11 [6,1,10,0,8,0,4,0,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step251060
  decide +kernel

theorem step251061 : Forces 13 101 12 [6,1,0,10,8,0,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step251062 : Forces 13 101 12 [6,1,11,10,8,0,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step251063 : Forces 13 101 12 [6,1,0,10,8,11,4,0,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x3262924c941c420c24418818c2)] ?_
  decide +kernel

theorem step251064 : Forces 13 101 12 [6,1,0,10,8,0,4,11,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step251065 : Forces 13 101 12 [6,1,0,10,8,0,4,0,9,11,3,2] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c7314318824418818c2)] ?_
  decide +kernel

theorem step164122 : Forces 13 101 11 [6,1,0,10,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step251061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251062⟩, True.intro⟩, True.intro⟩, step251063⟩, True.intro⟩, step251064⟩, True.intro⟩, step251065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251066 : Forces 13 101 12 [6,1,0,0,8,10,4,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step251067 : Forces 13 101 12 [6,1,11,0,8,10,4,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step251068 : Forces 13 101 12 [6,1,0,11,8,10,4,0,9,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c524a928389418420a2c518820c2),(1,p 0x3262924c941c420c24418818c2)] ?_
  decide +kernel

theorem step251069 : Forces 13 101 12 [6,1,0,0,8,10,4,11,9,0,3,2] [] Required := by
  refine priced 9996 [(508,p 0x64c5246290314714a3113c718830c2),(848,p 0xc94a48b1c318818c2),(169,p 0x48e18c4)] ?_
  decide +kernel

theorem step251070 : Forces 13 101 12 [6,1,0,0,8,10,4,0,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164123 : Forces 13 101 11 [6,1,0,0,8,10,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step251066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251067⟩, step251068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251069⟩, True.intro⟩, step251070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251071 : Forces 13 101 12 [6,1,0,0,8,0,4,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step403202 : Forces 13 101 14 [6,1,11,0,8,0,4,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step403203 : Forces 13 101 14 [6,1,11,13,8,0,4,10,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c83143988),(1,p 0x318c)] ?_
  decide +kernel

theorem step444369 : Forces 13 101 16 [6,1,11,0,8,13,4,10,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444370 : Forces 13 101 16 [6,1,11,15,8,13,4,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step444371 : Forces 13 101 16 [6,1,11,0,8,13,4,10,9,15,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step431751 : Forces 13 101 15 [6,1,11,0,8,13,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step444369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403204 : Forces 13 101 14 [6,1,11,0,8,13,4,10,9,0,3,2] [] Required := by
  refine advance 6 8 ?_ step431751
  decide +kernel

theorem step403205 : Forces 13 101 14 [6,1,11,0,8,0,4,10,9,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step347820 : Forces 13 101 13 [6,1,11,0,8,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step403202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403203⟩, True.intro⟩, step403204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251072 : Forces 13 101 12 [6,1,11,0,8,0,4,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step347820
  decide +kernel

theorem step251073 : Forces 13 101 12 [6,1,0,11,8,0,4,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step251074 : Forces 13 101 12 [6,1,0,0,8,11,4,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step251075 : Forces 13 101 12 [6,1,0,0,8,0,4,10,9,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164124 : Forces 13 101 11 [6,1,0,0,8,0,4,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step251071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251072⟩, step251073⟩, True.intro⟩, step251074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164125 : Forces 13 101 11 [6,1,0,0,8,0,4,0,9,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step98093 : Forces 13 101 10 [6,1,0,0,8,0,4,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step164120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164121⟩, step164122⟩, True.intro⟩, step164123⟩, True.intro⟩, step164124⟩, True.intro⟩, step164125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98094 : Forces 13 101 10 [6,1,0,0,8,0,4,0,0,9,3,2] [] Required := by
  refine priced 10004 [(323,p 0x1964c41c990628f2c518828c2),(645,p 0x194c841c78e628b24418818c2),(645,p 0xaa2420e3c631458e18c4),(1290,p 0x26890838731858e18c4)] ?_
  decide +kernel

theorem step47911 : Forces 13 101 9 [6,1,0,0,8,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98089⟩, step98090⟩, True.intro⟩, step98091⟩, True.intro⟩, step98092⟩, step98093⟩, step98094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98095 : Forces 13 101 10 [6,1,0,0,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step98096 : Forces 13 101 10 [6,1,9,0,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0x32ca64a0e21061e68841842082102),(667,p 0x194d321071a2908),(667,p 0x4d12107162108)] ?_
  decide +kernel

theorem step164126 : Forces 13 101 11 [6,1,0,9,0,8,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164127 : Forces 13 101 11 [6,1,10,9,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step164128 : Forces 13 101 11 [6,1,0,9,10,8,4,0,0,0,3,2] [] Required := by
  refine priced 9996 [(296,p 0x19659310712830941442083c718830c2),(74,p 0x19659310712830941442082c518828c2),(741,p 0x6594c941c420c24418820c2),(370,p 0x194d121070e18c4)] ?_
  decide +kernel

theorem step251076 : Forces 13 101 12 [6,1,0,9,0,8,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251077 : Forces 13 101 12 [6,1,11,9,0,8,4,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step251078 : Forces 13 101 12 [6,1,0,9,11,8,4,10,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e24418820c2)] ?_
  decide +kernel

theorem step251079 : Forces 13 101 12 [6,1,0,9,0,8,4,10,11,0,3,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524529029472239482c518820c2),(715,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step251080 : Forces 13 101 12 [6,1,0,9,0,8,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step164129 : Forces 13 101 11 [6,1,0,9,0,8,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step251076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251077⟩, True.intro⟩, step251078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251079⟩, step251080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164130 : Forces 13 101 11 [6,1,0,9,0,8,4,0,10,0,3,2] [] Required := by
  refine priced 9998 [(120,p 0x19314932620e31062a49483c718838c2),(121,p 0x19314932620e29062649483c718830c2),(1084,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step164131 : Forces 13 101 11 [6,1,0,9,0,8,4,0,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e314824418820c2),(714,p 0x26890838d14a40e18c4),(714,p 0x1344841c294a)] ?_
  decide +kernel

theorem step98097 : Forces 13 101 10 [6,1,0,9,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step164126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164127⟩, True.intro⟩, step164128⟩, True.intro⟩, True.intro⟩, step164129⟩, step164130⟩, step164131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98098 : Forces 13 101 10 [6,1,0,0,9,8,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x32ca64a0e250610828f2c518820c2),(953,p 0x19653250710830d24418818c2),(476,p 0x194d3210710830b1c318818c2)] ?_
  decide +kernel

theorem step98099 : Forces 13 101 10 [6,1,0,0,0,8,4,9,0,0,3,2] [] Required := by
  refine priced 10000 [(339,p 0x32c98940c49c624c4d33c718830c2),(847,p 0x195494a04a4e3cb24418818c2),(509,p 0x1925291648e18c4)] ?_
  decide +kernel

theorem step98100 : Forces 13 101 10 [6,1,0,0,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 10001 [(294,p 0x3262924c941c4a0c44f2c518820c2),(294,p 0x3262924c941c4a0c44f24418820c2),(588,p 0x3262924c941c420c3cd24418818c2),(589,p 0x325a924c941c420c3cb24418818c2)] ?_
  decide +kernel

theorem step98101 : Forces 13 101 10 [6,1,0,0,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step47912 : Forces 13 101 9 [6,1,0,0,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step98095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98096⟩, step98097⟩, step98098⟩, True.intro⟩, True.intro⟩, step98099⟩, step98100⟩, step98101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98102 : Forces 13 101 10 [6,1,0,0,0,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step98103 : Forces 13 101 10 [6,1,9,0,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x32a92940949c89a58841842082102),(1428,p 0x174c94a07962108),(1429,p 0x5494a46962108),(2857,p 0x294a)] ?_
  decide +kernel

theorem step164132 : Forces 13 101 11 [6,1,0,9,0,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164133 : Forces 13 101 11 [6,1,10,9,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step251081 : Forces 13 101 12 [6,1,0,9,10,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step251082 : Forces 13 101 12 [6,1,11,9,10,0,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step403206 : Forces 13 101 14 [6,1,0,9,10,11,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step403207 : Forces 13 101 14 [6,1,13,9,10,11,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step403208 : Forces 13 101 14 [6,1,0,9,10,11,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step403209 : Forces 13 101 14 [6,1,0,9,10,11,4,8,0,13,3,2] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c4a4c34618828c2),(1333,p 0x25290e18c4)] ?_
  decide +kernel

theorem step347821 : Forces 13 101 13 [6,1,0,9,10,11,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step403206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403208⟩, step403209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251083 : Forces 13 101 12 [6,1,0,9,10,11,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step347821
  decide +kernel

theorem step251084 : Forces 13 101 12 [6,1,0,9,10,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step251085 : Forces 13 101 12 [6,1,0,9,10,0,4,8,0,11,3,2] [] Required := by
  refine priced 10003 [(333,p 0x64c4a0624e4c8314418834618828c2),(334,p 0x64c4a0624e44831439882c518828c2),(1666,p 0x4a521cc60e18c4)] ?_
  decide +kernel

theorem step164134 : Forces 13 101 11 [6,1,0,9,10,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step251081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251082⟩, True.intro⟩, True.intro⟩, step251083⟩, True.intro⟩, True.intro⟩, step251084⟩, step251085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251086 : Forces 13 101 12 [6,1,0,9,0,10,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251087 : Forces 13 101 12 [6,1,11,9,0,10,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step403210 : Forces 13 101 14 [6,1,0,9,11,10,4,8,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step403211 : Forces 13 101 14 [6,1,13,9,11,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step403212 : Forces 13 101 14 [6,1,0,9,11,10,4,8,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step444372 : Forces 13 101 16 [6,1,0,9,11,10,4,8,0,13,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444373 : Forces 13 101 16 [6,1,15,9,11,10,4,8,0,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step444374 : Forces 13 101 16 [6,1,0,9,11,10,4,8,15,13,3,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step431752 : Forces 13 101 15 [6,1,0,9,11,10,4,8,0,13,3,2] [] Required := by
  refine splitGap ?_ step444372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403213 : Forces 13 101 14 [6,1,0,9,11,10,4,8,0,13,3,2] [] Required := by
  refine advance 5 7 ?_ step431752
  decide +kernel

theorem step347822 : Forces 13 101 13 [6,1,0,9,11,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step403210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403212⟩, step403213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251088 : Forces 13 101 12 [6,1,0,9,11,10,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step347822
  decide +kernel

theorem step251089 : Forces 13 101 12 [6,1,0,9,0,10,4,8,11,0,3,2] [] Required := by
  refine priced 9999 [(247,p 0x64c524629031472641482c518828c2),(123,p 0x64c52462902d472641482c518828c2),(247,p 0x64c52462902d472239482c518828c2),(741,p 0x1929491e294824418820c2)] ?_
  decide +kernel

theorem step251090 : Forces 13 101 12 [6,1,0,9,0,10,4,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step164135 : Forces 13 101 11 [6,1,0,9,0,10,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step251086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251087⟩, True.intro⟩, step251088⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251089⟩, step251090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164136 : Forces 13 101 11 [6,1,0,9,0,0,4,8,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40a51c9a239482c518828c2),(417,p 0x64a52489e294824418820c2)] ?_
  decide +kernel

theorem step164137 : Forces 13 101 11 [6,1,0,9,0,0,4,8,0,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c9a241482c518828c2),(3,p 0x12948f14a50e18c4)] ?_
  decide +kernel

theorem step98104 : Forces 13 101 10 [6,1,0,9,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step164132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164133⟩, True.intro⟩, step164134⟩, step164135⟩, True.intro⟩, True.intro⟩, step164136⟩, step164137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164138 : Forces 13 101 11 [6,1,0,0,9,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step164139 : Forces 13 101 11 [6,1,10,0,9,0,4,8,0,0,3,2] [] Required := by
  refine priced 5 [(1,p 0xcaa4a50252722398a2c420c2104),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step251091 : Forces 13 101 12 [6,1,0,10,9,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step251092 : Forces 13 101 12 [6,1,11,10,9,0,4,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step251093 : Forces 13 101 12 [6,1,0,10,9,11,4,8,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x65931281893894984a4a3c718828c2),(666,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251094 : Forces 13 101 12 [6,1,0,10,9,0,4,8,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step251095 : Forces 13 101 12 [6,1,0,10,9,0,4,8,0,11,3,2] [] Required := by
  refine priced 10003 [(333,p 0x64c4a0624e4c8314418834618828c2),(334,p 0x64c4a0624e44831439882c518828c2),(1666,p 0x4a521cc60e18c4)] ?_
  decide +kernel

theorem step164140 : Forces 13 101 11 [6,1,0,10,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step251091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251092⟩, True.intro⟩, True.intro⟩, step251093⟩, True.intro⟩, True.intro⟩, step251094⟩, step251095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164141 : Forces 13 101 11 [6,1,0,0,9,10,4,8,0,0,3,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step164142 : Forces 13 101 11 [6,1,0,0,9,0,4,8,10,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x19314918a40c51c992629134618828c2),(625,p 0x19314918a40c51c992628f2c518828c2),(1042,p 0x631848e18c4)] ?_
  decide +kernel

theorem step164143 : Forces 13 101 11 [6,1,0,0,9,0,4,8,0,10,3,2] [] Required := by
  refine priced 16 [(1,p 0xc98940c49c99062912c518828c2),(3,p 0x12948731848e18c4)] ?_
  decide +kernel

theorem step98105 : Forces 13 101 10 [6,1,0,0,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step164138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164139⟩, step164140⟩, True.intro⟩, step164141⟩, True.intro⟩, True.intro⟩, step164142⟩, step164143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98106 : Forces 13 101 10 [6,1,0,0,0,9,4,8,0,0,3,2] [] Required := by
  refine priced 9999 [(235,p 0x32c98940c49c524c4d134618828c2),(118,p 0x32c98940c49c4a4c4512c518820c2),(941,p 0x195494a04a4e3cb24418818c2),(588,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step98107 : Forces 13 101 10 [6,1,0,0,0,0,4,8,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x326292314818a3934d12c518828c2),(167,p 0x326292314816a3934cf2c518828c2),(167,p 0x326292314816a39344f2c518828c2),(166,p 0x3262922d4814a39344f2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step98108 : Forces 13 101 10 [6,1,0,0,0,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step47913 : Forces 13 101 9 [6,1,0,0,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step98102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98103⟩, step98104⟩, step98105⟩, step98106⟩, True.intro⟩, True.intro⟩, step98107⟩, step98108⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
