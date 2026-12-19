import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46500 : Forces 13 101 9 [3,1,0,0,6,0,5,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step46501 : Forces 13 101 9 [3,1,8,0,6,0,5,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step159908 : Forces 13 101 11 [3,1,0,8,6,0,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step159909 : Forces 13 101 11 [3,1,10,8,6,0,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step244236 : Forces 13 101 12 [3,1,0,8,6,10,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244237 : Forces 13 101 12 [3,1,11,8,6,10,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step244238 : Forces 13 101 12 [3,1,0,8,6,10,5,11,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step340108 : Forces 13 101 13 [3,1,0,8,6,10,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340109 : Forces 13 101 13 [3,1,12,8,6,10,5,0,11,0,7,2] [] Required := by
  refine collision 1 4 4 7 21 ?_
  decide +kernel

theorem step340110 : Forces 13 101 13 [3,1,0,8,6,10,5,12,11,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340111 : Forces 13 101 13 [3,1,0,8,6,10,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step244239 : Forces 13 101 12 [3,1,0,8,6,10,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step340108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340110⟩, True.intro⟩, step340111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340112 : Forces 13 101 13 [3,1,0,8,6,10,5,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step340113 : Forces 13 101 13 [3,1,12,8,6,10,5,0,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step399106 : Forces 13 101 14 [3,1,0,8,6,10,5,12,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399107 : Forces 13 101 14 [3,1,13,8,6,10,5,12,0,11,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399108 : Forces 13 101 14 [3,1,0,8,6,10,5,12,13,11,7,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step340114 : Forces 13 101 13 [3,1,0,8,6,10,5,12,0,11,7,2] [] Required := by
  refine splitGap ?_ step399106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399109 : Forces 13 101 14 [3,1,0,8,6,10,5,0,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step399110 : Forces 13 101 14 [3,1,13,8,6,10,5,0,12,11,7,2] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step399111 : Forces 13 101 14 [3,1,0,8,6,10,5,13,12,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step340115 : Forces 13 101 13 [3,1,0,8,6,10,5,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step399109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244240 : Forces 13 101 12 [3,1,0,8,6,10,5,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step340112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340114⟩, step340115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159910 : Forces 13 101 11 [3,1,0,8,6,10,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step244236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244238⟩, step244239⟩, step244240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244241 : Forces 13 101 12 [3,1,0,8,6,0,5,10,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244242 : Forces 13 101 12 [3,1,11,8,6,0,5,10,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340116 : Forces 13 101 13 [3,1,0,8,6,11,5,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340117 : Forces 13 101 13 [3,1,12,8,6,11,5,10,0,0,7,2] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step340118 : Forces 13 101 13 [3,1,0,8,6,11,5,10,12,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step399112 : Forces 13 101 14 [3,1,0,8,6,11,5,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step399113 : Forces 13 101 14 [3,1,13,8,6,11,5,10,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step399114 : Forces 13 101 14 [3,1,0,8,6,11,5,10,13,12,7,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step340119 : Forces 13 101 13 [3,1,0,8,6,11,5,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step399112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244243 : Forces 13 101 12 [3,1,0,8,6,11,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step340116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340118⟩, step340119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340120 : Forces 13 101 13 [3,1,0,8,6,0,5,10,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340121 : Forces 13 101 13 [3,1,12,8,6,0,5,10,11,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step340122 : Forces 13 101 13 [3,1,0,8,6,12,5,10,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step340123 : Forces 13 101 13 [3,1,0,8,6,0,5,10,11,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step244244 : Forces 13 101 12 [3,1,0,8,6,0,5,10,11,0,7,2] [] Required := by
  refine splitGap ?_ step340120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340121⟩, True.intro⟩, True.intro⟩, step340122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340124 : Forces 13 101 13 [3,1,0,8,6,0,5,10,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340125 : Forces 13 101 13 [3,1,12,8,6,0,5,10,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step340126 : Forces 13 101 13 [3,1,0,8,6,12,5,10,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step399115 : Forces 13 101 14 [3,1,0,8,6,0,5,10,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399116 : Forces 13 101 14 [3,1,13,8,6,0,5,10,12,11,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step399117 : Forces 13 101 14 [3,1,0,8,6,13,5,10,12,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step340127 : Forces 13 101 13 [3,1,0,8,6,0,5,10,12,11,7,2] [] Required := by
  refine splitGap ?_ step399115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399116⟩, True.intro⟩, True.intro⟩, step399117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244245 : Forces 13 101 12 [3,1,0,8,6,0,5,10,0,11,7,2] [] Required := by
  refine splitGap ?_ step340124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340125⟩, True.intro⟩, True.intro⟩, step340126⟩, True.intro⟩, True.intro⟩, step340127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159911 : Forces 13 101 11 [3,1,0,8,6,0,5,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step244241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244242⟩, True.intro⟩, True.intro⟩, step244243⟩, True.intro⟩, True.intro⟩, step244244⟩, step244245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244246 : Forces 13 101 12 [3,1,0,8,6,0,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244247 : Forces 13 101 12 [3,1,11,8,6,0,5,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step340128 : Forces 13 101 13 [3,1,0,8,6,11,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340129 : Forces 13 101 13 [3,1,12,8,6,11,5,0,10,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340130 : Forces 13 101 13 [3,1,0,8,6,11,5,12,10,0,7,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step340131 : Forces 13 101 13 [3,1,0,8,6,11,5,0,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step244248 : Forces 13 101 12 [3,1,0,8,6,11,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step340128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340130⟩, True.intro⟩, step340131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340132 : Forces 13 101 13 [3,1,0,8,6,0,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340133 : Forces 13 101 13 [3,1,12,8,6,0,5,11,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step340134 : Forces 13 101 13 [3,1,0,8,6,12,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step340135 : Forces 13 101 13 [3,1,0,8,6,0,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step244249 : Forces 13 101 12 [3,1,0,8,6,0,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step340132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340133⟩, True.intro⟩, True.intro⟩, step340134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340136 : Forces 13 101 13 [3,1,0,8,6,0,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340137 : Forces 13 101 13 [3,1,12,8,6,0,5,0,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step340138 : Forces 13 101 13 [3,1,0,8,6,12,5,0,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step399118 : Forces 13 101 14 [3,1,0,8,6,0,5,12,10,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399119 : Forces 13 101 14 [3,1,13,8,6,0,5,12,10,11,7,2] [] Required := by
  refine collision 1 5 8 11 28 ?_
  decide +kernel

theorem step399120 : Forces 13 101 14 [3,1,0,8,6,13,5,12,10,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step340139 : Forces 13 101 13 [3,1,0,8,6,0,5,12,10,11,7,2] [] Required := by
  refine splitGap ?_ step399118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399119⟩, True.intro⟩, True.intro⟩, step399120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244250 : Forces 13 101 12 [3,1,0,8,6,0,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step340136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340137⟩, True.intro⟩, True.intro⟩, step340138⟩, True.intro⟩, step340139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159912 : Forces 13 101 11 [3,1,0,8,6,0,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step244246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244247⟩, True.intro⟩, True.intro⟩, step244248⟩, True.intro⟩, step244249⟩, True.intro⟩, step244250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244251 : Forces 13 101 12 [3,1,0,8,6,0,5,0,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244252 : Forces 13 101 12 [3,1,11,8,6,0,5,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step244253 : Forces 13 101 12 [3,1,0,8,6,11,5,0,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step340140 : Forces 13 101 13 [3,1,0,8,6,0,5,11,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340141 : Forces 13 101 13 [3,1,12,8,6,0,5,11,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340142 : Forces 13 101 13 [3,1,0,8,6,12,5,11,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step399121 : Forces 13 101 14 [3,1,0,8,6,0,5,11,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step399122 : Forces 13 101 14 [3,1,13,8,6,0,5,11,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399123 : Forces 13 101 14 [3,1,0,8,6,13,5,11,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step340143 : Forces 13 101 13 [3,1,0,8,6,0,5,11,12,10,7,2] [] Required := by
  refine splitGap ?_ step399121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399122⟩, True.intro⟩, True.intro⟩, step399123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244254 : Forces 13 101 12 [3,1,0,8,6,0,5,11,0,10,7,2] [] Required := by
  refine splitGap ?_ step340140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340141⟩, True.intro⟩, True.intro⟩, step340142⟩, True.intro⟩, True.intro⟩, step340143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340144 : Forces 13 101 13 [3,1,0,8,6,0,5,0,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340145 : Forces 13 101 13 [3,1,12,8,6,0,5,0,11,10,7,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step340146 : Forces 13 101 13 [3,1,0,8,6,12,5,0,11,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step340147 : Forces 13 101 13 [3,1,0,8,6,0,5,12,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step244255 : Forces 13 101 12 [3,1,0,8,6,0,5,0,11,10,7,2] [] Required := by
  refine splitGap ?_ step340144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340145⟩, True.intro⟩, True.intro⟩, step340146⟩, True.intro⟩, step340147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159913 : Forces 13 101 11 [3,1,0,8,6,0,5,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step244251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244252⟩, True.intro⟩, True.intro⟩, step244253⟩, True.intro⟩, step244254⟩, step244255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95400 : Forces 13 101 10 [3,1,0,8,6,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159909⟩, True.intro⟩, True.intro⟩, step159910⟩, True.intro⟩, step159911⟩, step159912⟩, step159913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46502 : Forces 13 101 9 [3,1,0,8,6,0,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95400
  decide +kernel

theorem step159914 : Forces 13 101 11 [3,1,0,0,6,8,5,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step159915 : Forces 13 101 11 [3,1,10,0,6,8,5,0,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step244256 : Forces 13 101 12 [3,1,0,10,6,8,5,0,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step244257 : Forces 13 101 12 [3,1,11,10,6,8,5,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a),(1,p 0x6594c941c420c),(1,p 0x329a6420e)] ?_
  decide +kernel

theorem step244258 : Forces 13 101 12 [3,1,0,10,6,8,5,11,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340148 : Forces 13 101 13 [3,1,0,10,6,8,5,0,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340149 : Forces 13 101 13 [3,1,12,10,6,8,5,0,11,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step340150 : Forces 13 101 13 [3,1,0,10,6,8,5,12,11,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340151 : Forces 13 101 13 [3,1,0,10,6,8,5,0,11,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step244259 : Forces 13 101 12 [3,1,0,10,6,8,5,0,11,0,7,2] [] Required := by
  refine splitGap ?_ step340148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340150⟩, True.intro⟩, step340151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340152 : Forces 13 101 13 [3,1,0,10,6,8,5,0,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step340153 : Forces 13 101 13 [3,1,12,10,6,8,5,0,0,11,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step340154 : Forces 13 101 13 [3,1,0,10,6,8,5,12,0,11,7,2] [] Required := by
  refine priced 2 [(1,p 0x25290e18c4),(1,p 0x4a52)] ?_
  decide +kernel

theorem step443630 : Forces 13 101 16 [3,1,0,10,6,8,5,0,12,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step443631 : Forces 13 101 16 [3,1,15,10,6,8,5,0,12,11,7,2] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step443632 : Forces 13 101 16 [3,1,0,10,6,8,5,15,12,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step430275 : Forces 13 101 15 [3,1,0,10,6,8,5,0,12,11,7,2] [] Required := by
  refine splitGap ?_ step443630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399124 : Forces 13 101 14 [3,1,0,10,6,8,5,0,12,11,7,2] [] Required := by
  refine advance 4 6 ?_ step430275
  decide +kernel

theorem step340155 : Forces 13 101 13 [3,1,0,10,6,8,5,0,12,11,7,2] [] Required := by
  refine advance 5 7 ?_ step399124
  decide +kernel

theorem step244260 : Forces 13 101 12 [3,1,0,10,6,8,5,0,0,11,7,2] [] Required := by
  refine splitGap ?_ step340152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340154⟩, step340155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159916 : Forces 13 101 11 [3,1,0,10,6,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step244256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244258⟩, step244259⟩, step244260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159917 : Forces 13 101 11 [3,1,0,0,6,8,5,10,0,0,7,2] [] Required := by
  refine priced 10007 [(213,p 0x1964c4a0624e31261492933c718838c2),(213,p 0x1964c4a0624e29261292933c718830c2),(1276,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244261 : Forces 13 101 12 [3,1,0,0,6,8,5,0,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244262 : Forces 13 101 12 [3,1,11,0,6,8,5,0,10,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x62944c841c2908),(1,p 0x14a5084202908)] ?_
  decide +kernel

theorem step340156 : Forces 13 101 13 [3,1,0,11,6,8,5,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340157 : Forces 13 101 13 [3,1,12,11,6,8,5,0,10,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step340158 : Forces 13 101 13 [3,1,0,11,6,8,5,12,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step340159 : Forces 13 101 13 [3,1,0,11,6,8,5,0,10,12,7,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step244263 : Forces 13 101 12 [3,1,0,11,6,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step340156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340158⟩, True.intro⟩, step340159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340160 : Forces 13 101 13 [3,1,0,0,6,8,5,11,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340161 : Forces 13 101 13 [3,1,12,0,6,8,5,11,10,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step340162 : Forces 13 101 13 [3,1,0,12,6,8,5,11,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step340163 : Forces 13 101 13 [3,1,0,0,6,8,5,11,10,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step244264 : Forces 13 101 12 [3,1,0,0,6,8,5,11,10,0,7,2] [] Required := by
  refine splitGap ?_ step340160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340161⟩, step340162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340164 : Forces 13 101 13 [3,1,0,0,6,8,5,0,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step340165 : Forces 13 101 13 [3,1,12,0,6,8,5,0,10,11,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step340166 : Forces 13 101 13 [3,1,0,12,6,8,5,0,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step340167 : Forces 13 101 13 [3,1,0,0,6,8,5,12,10,11,7,2] [] Required := by
  refine priced 10002 [(96,p 0x133c718838c2),(385,p 0x113c718830c2),(1057,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step244265 : Forces 13 101 12 [3,1,0,0,6,8,5,0,10,11,7,2] [] Required := by
  refine splitGap ?_ step340164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340165⟩, step340166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159918 : Forces 13 101 11 [3,1,0,0,6,8,5,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step244261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244262⟩, step244263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244264⟩, True.intro⟩, step244265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159919 : Forces 13 101 11 [3,1,0,0,6,8,5,0,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step95401 : Forces 13 101 10 [3,1,0,0,6,8,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step159914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159915⟩, step159916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159917⟩, step159918⟩, step159919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46503 : Forces 13 101 9 [3,1,0,0,6,8,5,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95401
  decide +kernel

theorem step159920 : Forces 13 101 11 [3,1,0,0,6,0,5,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step159921 : Forces 13 101 11 [3,1,10,0,6,0,5,8,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step244266 : Forces 13 101 12 [3,1,0,10,6,0,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step244267 : Forces 13 101 12 [3,1,11,10,6,0,5,8,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step244268 : Forces 13 101 12 [3,1,0,10,6,11,5,8,0,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step340168 : Forces 13 101 13 [3,1,0,10,6,0,5,8,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340169 : Forces 13 101 13 [3,1,12,10,6,0,5,8,11,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340170 : Forces 13 101 13 [3,1,0,10,6,12,5,8,11,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340171 : Forces 13 101 13 [3,1,0,10,6,0,5,8,11,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step244269 : Forces 13 101 12 [3,1,0,10,6,0,5,8,11,0,7,2] [] Required := by
  refine splitGap ?_ step340168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340169⟩, True.intro⟩, True.intro⟩, step340170⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340172 : Forces 13 101 13 [3,1,0,10,6,0,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step340173 : Forces 13 101 13 [3,1,12,10,6,0,5,8,0,11,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340174 : Forces 13 101 13 [3,1,0,10,6,12,5,8,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step340175 : Forces 13 101 13 [3,1,0,10,6,0,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244270 : Forces 13 101 12 [3,1,0,10,6,0,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step340172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340173⟩, True.intro⟩, True.intro⟩, step340174⟩, True.intro⟩, True.intro⟩, step340175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159922 : Forces 13 101 11 [3,1,0,10,6,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step244266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244267⟩, True.intro⟩, True.intro⟩, step244268⟩, True.intro⟩, True.intro⟩, step244269⟩, step244270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244271 : Forces 13 101 12 [3,1,0,0,6,10,5,8,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step244272 : Forces 13 101 12 [3,1,11,0,6,10,5,8,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340176 : Forces 13 101 13 [3,1,0,11,6,10,5,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step340177 : Forces 13 101 13 [3,1,12,11,6,10,5,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340178 : Forces 13 101 13 [3,1,0,11,6,10,5,8,12,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step340179 : Forces 13 101 13 [3,1,0,11,6,10,5,8,0,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step244273 : Forces 13 101 12 [3,1,0,11,6,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step340176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340178⟩, step340179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244274 : Forces 13 101 12 [3,1,0,0,6,10,5,8,11,0,7,2] [] Required := by
  refine priced 9997 [(263,p 0x64c5246290314714a3133c718830c2),(263,p 0x326292314814a3912c518828c2),(1316,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340180 : Forces 13 101 13 [3,1,0,0,6,10,5,8,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step340181 : Forces 13 101 13 [3,1,12,0,6,10,5,8,0,11,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340182 : Forces 13 101 13 [3,1,0,12,6,10,5,8,0,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step340183 : Forces 13 101 13 [3,1,0,0,6,10,5,8,12,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244275 : Forces 13 101 12 [3,1,0,0,6,10,5,8,0,11,7,2] [] Required := by
  refine splitGap ?_ step340180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340181⟩, step340182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159923 : Forces 13 101 11 [3,1,0,0,6,10,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step244271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244272⟩, step244273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244274⟩, step244275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244276 : Forces 13 101 12 [3,1,0,0,6,0,5,8,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step430276 : Forces 13 101 15 [3,1,11,0,6,0,5,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step449009 : Forces 13 101 17 [3,1,11,14,6,0,5,8,10,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step449010 : Forces 13 101 17 [3,1,11,14,6,16,5,8,10,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step449011 : Forces 13 101 17 [3,1,11,14,6,0,5,8,10,16,7,2] [] Required := by
  refine collision 2 4 9 12 25 ?_
  decide +kernel

theorem step443633 : Forces 13 101 16 [3,1,11,14,6,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step449009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430277 : Forces 13 101 15 [3,1,11,14,6,0,5,8,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step443633
  decide +kernel

theorem step449012 : Forces 13 101 17 [3,1,11,0,6,14,5,8,10,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449013 : Forces 13 101 17 [3,1,11,16,6,14,5,8,10,0,7,2] [] Required := by
  refine collision 0 5 5 9 37 ?_
  decide +kernel

theorem step449014 : Forces 13 101 17 [3,1,11,0,6,14,5,8,10,16,7,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step443634 : Forces 13 101 16 [3,1,11,0,6,14,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step449012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430278 : Forces 13 101 15 [3,1,11,0,6,14,5,8,10,0,7,2] [] Required := by
  refine advance 0 3 ?_ step443634
  decide +kernel

theorem step430279 : Forces 13 101 15 [3,1,11,0,6,0,5,8,10,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step399125 : Forces 13 101 14 [3,1,11,0,6,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step430276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430277⟩, True.intro⟩, step430278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340184 : Forces 13 101 13 [3,1,11,0,6,0,5,8,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step399125
  decide +kernel

theorem step244277 : Forces 13 101 12 [3,1,11,0,6,0,5,8,10,0,7,2] [] Required := by
  refine advance 1 3 ?_ step340184
  decide +kernel

theorem step340185 : Forces 13 101 13 [3,1,0,11,6,0,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340186 : Forces 13 101 13 [3,1,12,11,6,0,5,8,10,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step340187 : Forces 13 101 13 [3,1,0,11,6,12,5,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step340188 : Forces 13 101 13 [3,1,0,11,6,0,5,8,10,12,7,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step244278 : Forces 13 101 12 [3,1,0,11,6,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step340185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340186⟩, True.intro⟩, True.intro⟩, step340187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340189 : Forces 13 101 13 [3,1,0,0,6,11,5,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340190 : Forces 13 101 13 [3,1,12,0,6,11,5,8,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step340191 : Forces 13 101 13 [3,1,0,12,6,11,5,8,10,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340192 : Forces 13 101 13 [3,1,0,0,6,11,5,8,10,12,7,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step244279 : Forces 13 101 12 [3,1,0,0,6,11,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step340189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340190⟩, step340191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244280 : Forces 13 101 12 [3,1,0,0,6,0,5,8,10,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step159924 : Forces 13 101 11 [3,1,0,0,6,0,5,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step244276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244277⟩, step244278⟩, True.intro⟩, step244279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244281 : Forces 13 101 12 [3,1,0,0,6,0,5,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step244282 : Forces 13 101 12 [3,1,11,0,6,0,5,8,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step244283 : Forces 13 101 12 [3,1,0,11,6,0,5,8,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step244284 : Forces 13 101 12 [3,1,0,0,6,11,5,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step244285 : Forces 13 101 12 [3,1,0,0,6,0,5,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159925 : Forces 13 101 11 [3,1,0,0,6,0,5,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step244281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244282⟩, step244283⟩, True.intro⟩, step244284⟩, True.intro⟩, True.intro⟩, step244285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95402 : Forces 13 101 10 [3,1,0,0,6,0,5,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step159920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159921⟩, step159922⟩, True.intro⟩, step159923⟩, True.intro⟩, True.intro⟩, step159924⟩, step159925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46504 : Forces 13 101 9 [3,1,0,0,6,0,5,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95402
  decide +kernel

theorem step159926 : Forces 13 101 11 [3,1,0,0,6,0,5,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step340193 : Forces 13 101 13 [3,1,10,0,6,0,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step340194 : Forces 13 101 13 [3,1,10,12,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step399126 : Forces 13 101 14 [3,1,10,0,6,12,5,0,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step399127 : Forces 13 101 14 [3,1,10,13,6,12,5,0,8,0,7,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step399128 : Forces 13 101 14 [3,1,10,0,6,12,5,13,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step443635 : Forces 13 101 16 [3,1,10,0,6,12,5,0,8,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step443636 : Forces 13 101 16 [3,1,10,15,6,12,5,0,8,13,7,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step443637 : Forces 13 101 16 [3,1,10,0,6,12,5,15,8,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step430280 : Forces 13 101 15 [3,1,10,0,6,12,5,0,8,13,7,2] [] Required := by
  refine splitGap ?_ step443635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443636⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399129 : Forces 13 101 14 [3,1,10,0,6,12,5,0,8,13,7,2] [] Required := by
  refine advance 0 3 ?_ step430280
  decide +kernel

theorem step340195 : Forces 13 101 13 [3,1,10,0,6,12,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step399126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399128⟩, True.intro⟩, step399129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399130 : Forces 13 101 14 [3,1,10,0,6,0,5,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step399131 : Forces 13 101 14 [3,1,10,13,6,0,5,12,8,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step443638 : Forces 13 101 16 [3,1,10,0,6,13,5,12,8,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443639 : Forces 13 101 16 [3,1,10,15,6,13,5,12,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443640 : Forces 13 101 16 [3,1,10,0,6,13,5,12,8,15,7,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step430281 : Forces 13 101 15 [3,1,10,0,6,13,5,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step443638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399132 : Forces 13 101 14 [3,1,10,0,6,13,5,12,8,0,7,2] [] Required := by
  refine advance 0 3 ?_ step430281
  decide +kernel

theorem step399133 : Forces 13 101 14 [3,1,10,0,6,0,5,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step340196 : Forces 13 101 13 [3,1,10,0,6,0,5,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step399130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399131⟩, True.intro⟩, step399132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399134 : Forces 13 101 14 [3,1,10,0,6,0,5,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step399135 : Forces 13 101 14 [3,1,10,13,6,0,5,0,8,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step399136 : Forces 13 101 14 [3,1,10,0,6,13,5,0,8,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step399137 : Forces 13 101 14 [3,1,10,0,6,0,5,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step340197 : Forces 13 101 13 [3,1,10,0,6,0,5,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step399134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399135⟩, True.intro⟩, step399136⟩, True.intro⟩, step399137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244286 : Forces 13 101 12 [3,1,10,0,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step340193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step340194⟩, True.intro⟩, step340195⟩, True.intro⟩, step340196⟩, True.intro⟩, step340197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159927 : Forces 13 101 11 [3,1,10,0,6,0,5,0,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step244286
  decide +kernel

theorem step244287 : Forces 13 101 12 [3,1,0,10,6,0,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244288 : Forces 13 101 12 [3,1,11,10,6,0,5,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step244289 : Forces 13 101 12 [3,1,0,10,6,11,5,0,8,0,7,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step244290 : Forces 13 101 12 [3,1,0,10,6,0,5,11,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340198 : Forces 13 101 13 [3,1,0,10,6,0,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340199 : Forces 13 101 13 [3,1,12,10,6,0,5,0,8,11,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step340200 : Forces 13 101 13 [3,1,0,10,6,12,5,0,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step340201 : Forces 13 101 13 [3,1,0,10,6,0,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244291 : Forces 13 101 12 [3,1,0,10,6,0,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step340198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340199⟩, True.intro⟩, True.intro⟩, step340200⟩, True.intro⟩, step340201⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159928 : Forces 13 101 11 [3,1,0,10,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step244287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244288⟩, True.intro⟩, True.intro⟩, step244289⟩, True.intro⟩, step244290⟩, True.intro⟩, step244291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244292 : Forces 13 101 12 [3,1,0,0,6,10,5,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244293 : Forces 13 101 12 [3,1,11,0,6,10,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340202 : Forces 13 101 13 [3,1,0,11,6,10,5,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340203 : Forces 13 101 13 [3,1,12,11,6,10,5,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step340204 : Forces 13 101 13 [3,1,0,11,6,10,5,12,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step340205 : Forces 13 101 13 [3,1,0,11,6,10,5,0,8,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step244294 : Forces 13 101 12 [3,1,0,11,6,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step340202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340204⟩, True.intro⟩, step340205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244295 : Forces 13 101 12 [3,1,0,0,6,10,5,11,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step340206 : Forces 13 101 13 [3,1,0,0,6,10,5,0,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step340207 : Forces 13 101 13 [3,1,12,0,6,10,5,0,8,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step340208 : Forces 13 101 13 [3,1,0,12,6,10,5,0,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step340209 : Forces 13 101 13 [3,1,0,0,6,10,5,12,8,11,7,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step244296 : Forces 13 101 12 [3,1,0,0,6,10,5,0,8,11,7,2] [] Required := by
  refine splitGap ?_ step340206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340207⟩, step340208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159929 : Forces 13 101 11 [3,1,0,0,6,10,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step244292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244293⟩, step244294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244295⟩, True.intro⟩, step244296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244297 : Forces 13 101 12 [3,1,0,0,6,0,5,10,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step244298 : Forces 13 101 12 [3,1,11,0,6,0,5,10,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340210 : Forces 13 101 13 [3,1,0,11,6,0,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340211 : Forces 13 101 13 [3,1,12,11,6,0,5,10,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step340212 : Forces 13 101 13 [3,1,0,11,6,12,5,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step340213 : Forces 13 101 13 [3,1,0,11,6,0,5,10,8,12,7,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step244299 : Forces 13 101 12 [3,1,0,11,6,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step340210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340211⟩, True.intro⟩, True.intro⟩, step340212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340214 : Forces 13 101 13 [3,1,0,0,6,11,5,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340215 : Forces 13 101 13 [3,1,12,0,6,11,5,10,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340216 : Forces 13 101 13 [3,1,0,12,6,11,5,10,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step340217 : Forces 13 101 13 [3,1,0,0,6,11,5,10,8,12,7,2] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step244300 : Forces 13 101 12 [3,1,0,0,6,11,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step340214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340215⟩, step340216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244301 : Forces 13 101 12 [3,1,0,0,6,0,5,10,8,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step159930 : Forces 13 101 11 [3,1,0,0,6,0,5,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step244297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244298⟩, step244299⟩, True.intro⟩, step244300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244302 : Forces 13 101 12 [3,1,0,0,6,0,5,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244303 : Forces 13 101 12 [3,1,11,0,6,0,5,0,8,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step244304 : Forces 13 101 12 [3,1,0,11,6,0,5,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step244305 : Forces 13 101 12 [3,1,0,0,6,11,5,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step244306 : Forces 13 101 12 [3,1,0,0,6,0,5,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step159931 : Forces 13 101 11 [3,1,0,0,6,0,5,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step244302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244303⟩, step244304⟩, True.intro⟩, step244305⟩, True.intro⟩, step244306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95403 : Forces 13 101 10 [3,1,0,0,6,0,5,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step159926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159927⟩, step159928⟩, True.intro⟩, step159929⟩, True.intro⟩, step159930⟩, True.intro⟩, step159931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46505 : Forces 13 101 9 [3,1,0,0,6,0,5,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step95403
  decide +kernel

theorem step159932 : Forces 13 101 11 [3,1,0,0,6,0,5,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step159933 : Forces 13 101 11 [3,1,10,0,6,0,5,0,0,8,7,2] [] Required := by
  refine priced 10002 [(667,p 0xcaa4a0e44731458a41852082902),(2000,p 0xaa2420e3c63142908),(666,p 0x2a89083863182108)] ?_
  decide +kernel

theorem step244307 : Forces 13 101 12 [3,1,0,10,6,0,5,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244308 : Forces 13 101 12 [3,1,11,10,6,0,5,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step244309 : Forces 13 101 12 [3,1,0,10,6,11,5,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step244310 : Forces 13 101 12 [3,1,0,10,6,0,5,11,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step340218 : Forces 13 101 13 [3,1,0,10,6,0,5,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340219 : Forces 13 101 13 [3,1,12,10,6,0,5,0,11,8,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step340220 : Forces 13 101 13 [3,1,0,10,6,12,5,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340221 : Forces 13 101 13 [3,1,0,10,6,0,5,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244311 : Forces 13 101 12 [3,1,0,10,6,0,5,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step340218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340219⟩, True.intro⟩, True.intro⟩, step340220⟩, True.intro⟩, step340221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159934 : Forces 13 101 11 [3,1,0,10,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step244307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244308⟩, True.intro⟩, True.intro⟩, step244309⟩, True.intro⟩, step244310⟩, step244311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159935 : Forces 13 101 11 [3,1,0,0,6,10,5,0,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step159936 : Forces 13 101 11 [3,1,0,0,6,0,5,10,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step244312 : Forces 13 101 12 [3,1,0,0,6,0,5,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244313 : Forces 13 101 12 [3,1,11,0,6,0,5,0,10,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step244314 : Forces 13 101 12 [3,1,0,11,6,0,5,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step244315 : Forces 13 101 12 [3,1,0,0,6,11,5,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step244316 : Forces 13 101 12 [3,1,0,0,6,0,5,11,10,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step159937 : Forces 13 101 11 [3,1,0,0,6,0,5,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step244312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244313⟩, step244314⟩, True.intro⟩, step244315⟩, True.intro⟩, step244316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95404 : Forces 13 101 10 [3,1,0,0,6,0,5,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step159932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159933⟩, step159934⟩, True.intro⟩, step159935⟩, True.intro⟩, step159936⟩, step159937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46506 : Forces 13 101 9 [3,1,0,0,6,0,5,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step95404
  decide +kernel

theorem step20362 : Forces 13 101 8 [3,1,0,0,6,0,5,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step46500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46501⟩, step46502⟩, True.intro⟩, step46503⟩, True.intro⟩, step46504⟩, step46505⟩, step46506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20363 : Forces 13 101 8 [3,1,0,0,0,6,5,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step20364 : Forces 13 101 8 [3,1,7,0,0,6,5,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

end Pure13L101
