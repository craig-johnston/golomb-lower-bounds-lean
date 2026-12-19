import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46981 : Forces 13 101 9 [3,1,0,0,0,0,6,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step46982 : Forces 13 101 9 [3,1,8,0,0,0,6,0,5,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step161196 : Forces 13 101 11 [3,1,0,8,0,0,6,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161197 : Forces 13 101 11 [3,1,10,8,0,0,6,0,5,0,7,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step246138 : Forces 13 101 12 [3,1,0,8,10,0,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246139 : Forces 13 101 12 [3,1,11,8,10,0,6,0,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step342188 : Forces 13 101 13 [3,1,0,8,10,11,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342189 : Forces 13 101 13 [3,1,12,8,10,11,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step342190 : Forces 13 101 13 [3,1,0,8,10,11,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342191 : Forces 13 101 13 [3,1,0,8,10,11,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step246140 : Forces 13 101 12 [3,1,0,8,10,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342190⟩, True.intro⟩, step342191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342192 : Forces 13 101 13 [3,1,0,8,10,0,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342193 : Forces 13 101 13 [3,1,12,8,10,0,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342194 : Forces 13 101 13 [3,1,0,8,10,12,6,11,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step342195 : Forces 13 101 13 [3,1,0,8,10,0,6,11,5,12,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246141 : Forces 13 101 12 [3,1,0,8,10,0,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step342192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342193⟩, True.intro⟩, True.intro⟩, step342194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246142 : Forces 13 101 12 [3,1,0,8,10,0,6,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step161198 : Forces 13 101 11 [3,1,0,8,10,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246139⟩, True.intro⟩, True.intro⟩, step246140⟩, True.intro⟩, step246141⟩, True.intro⟩, step246142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246143 : Forces 13 101 12 [3,1,0,8,0,10,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step246144 : Forces 13 101 12 [3,1,11,8,0,10,6,0,5,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x64c524a92838941878c520528c2944)] ?_
  decide +kernel

theorem step342196 : Forces 13 101 13 [3,1,0,8,11,10,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342197 : Forces 13 101 13 [3,1,12,8,11,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step400366 : Forces 13 101 14 [3,1,0,8,11,10,6,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400367 : Forces 13 101 14 [3,1,13,8,11,10,6,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400368 : Forces 13 101 14 [3,1,0,8,11,10,6,12,5,13,7,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step342198 : Forces 13 101 13 [3,1,0,8,11,10,6,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400367⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342199 : Forces 13 101 13 [3,1,0,8,11,10,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step246145 : Forces 13 101 12 [3,1,0,8,11,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342197⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342198⟩, True.intro⟩, step342199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246146 : Forces 13 101 12 [3,1,0,8,0,10,6,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246147 : Forces 13 101 12 [3,1,0,8,0,10,6,0,5,11,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161199 : Forces 13 101 11 [3,1,0,8,0,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246144⟩, True.intro⟩, step246145⟩, True.intro⟩, True.intro⟩, step246146⟩, True.intro⟩, step246147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246148 : Forces 13 101 12 [3,1,0,8,0,0,6,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246149 : Forces 13 101 12 [3,1,11,8,0,0,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342200 : Forces 13 101 13 [3,1,0,8,11,0,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342201 : Forces 13 101 13 [3,1,12,8,11,0,6,10,5,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step400369 : Forces 13 101 14 [3,1,0,8,11,12,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400370 : Forces 13 101 14 [3,1,13,8,11,12,6,10,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step400371 : Forces 13 101 14 [3,1,0,8,11,12,6,10,5,13,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step342202 : Forces 13 101 13 [3,1,0,8,11,12,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step400369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342203 : Forces 13 101 13 [3,1,0,8,11,0,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step246150 : Forces 13 101 12 [3,1,0,8,11,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342201⟩, True.intro⟩, True.intro⟩, step342202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342204 : Forces 13 101 13 [3,1,0,8,0,11,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342205 : Forces 13 101 13 [3,1,12,8,0,11,6,10,5,0,7,2] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step400372 : Forces 13 101 14 [3,1,0,8,12,11,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400373 : Forces 13 101 14 [3,1,13,8,12,11,6,10,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step400374 : Forces 13 101 14 [3,1,0,8,12,11,6,10,5,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step342206 : Forces 13 101 13 [3,1,0,8,12,11,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step400372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342207 : Forces 13 101 13 [3,1,0,8,0,11,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step246151 : Forces 13 101 12 [3,1,0,8,0,11,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342205⟩, True.intro⟩, step342206⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246152 : Forces 13 101 12 [3,1,0,8,0,0,6,10,5,11,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161200 : Forces 13 101 11 [3,1,0,8,0,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step246148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246149⟩, True.intro⟩, step246150⟩, step246151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161201 : Forces 13 101 11 [3,1,0,8,0,0,6,0,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step96344 : Forces 13 101 10 [3,1,0,8,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161197⟩, True.intro⟩, step161198⟩, step161199⟩, True.intro⟩, step161200⟩, True.intro⟩, step161201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46983 : Forces 13 101 9 [3,1,0,8,0,0,6,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96344
  decide +kernel

theorem step161202 : Forces 13 101 11 [3,1,0,0,8,0,6,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step342208 : Forces 13 101 13 [3,1,10,0,8,0,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step342209 : Forces 13 101 13 [3,1,10,12,8,0,6,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step400375 : Forces 13 101 14 [3,1,10,0,8,12,6,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400376 : Forces 13 101 14 [3,1,10,13,8,12,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(1666,p 0x4210)] ?_
  decide +kernel

theorem step400377 : Forces 13 101 14 [3,1,10,0,8,12,6,13,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step400378 : Forces 13 101 14 [3,1,10,0,8,12,6,0,5,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step342210 : Forces 13 101 13 [3,1,10,0,8,12,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400377⟩, True.intro⟩, step400378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400379 : Forces 13 101 14 [3,1,10,0,8,0,6,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step400380 : Forces 13 101 14 [3,1,10,13,8,0,6,12,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step443825 : Forces 13 101 16 [3,1,10,0,8,13,6,12,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443826 : Forces 13 101 16 [3,1,10,15,8,13,6,12,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step443827 : Forces 13 101 16 [3,1,10,0,8,13,6,12,5,15,7,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step430745 : Forces 13 101 15 [3,1,10,0,8,13,6,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step443825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400381 : Forces 13 101 14 [3,1,10,0,8,13,6,12,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step430745
  decide +kernel

theorem step400382 : Forces 13 101 14 [3,1,10,0,8,0,6,12,5,13,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step342211 : Forces 13 101 13 [3,1,10,0,8,0,6,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400380⟩, True.intro⟩, step400381⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342212 : Forces 13 101 13 [3,1,10,0,8,0,6,0,5,12,7,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step246153 : Forces 13 101 12 [3,1,10,0,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342209⟩, True.intro⟩, step342210⟩, True.intro⟩, step342211⟩, True.intro⟩, step342212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161203 : Forces 13 101 11 [3,1,10,0,8,0,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step246153
  decide +kernel

theorem step246154 : Forces 13 101 12 [3,1,0,10,8,0,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246155 : Forces 13 101 12 [3,1,11,10,8,0,6,0,5,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step342213 : Forces 13 101 13 [3,1,0,10,8,11,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342214 : Forces 13 101 13 [3,1,12,10,8,11,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step342215 : Forces 13 101 13 [3,1,0,10,8,11,6,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342216 : Forces 13 101 13 [3,1,0,10,8,11,6,0,5,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step246156 : Forces 13 101 12 [3,1,0,10,8,11,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342215⟩, True.intro⟩, step342216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342217 : Forces 13 101 13 [3,1,0,10,8,0,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342218 : Forces 13 101 13 [3,1,12,10,8,0,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342219 : Forces 13 101 13 [3,1,0,10,8,12,6,11,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step342220 : Forces 13 101 13 [3,1,0,10,8,0,6,11,5,12,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246157 : Forces 13 101 12 [3,1,0,10,8,0,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step342217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342218⟩, True.intro⟩, True.intro⟩, step342219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246158 : Forces 13 101 12 [3,1,0,10,8,0,6,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step161204 : Forces 13 101 11 [3,1,0,10,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246155⟩, True.intro⟩, True.intro⟩, step246156⟩, True.intro⟩, step246157⟩, True.intro⟩, step246158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246159 : Forces 13 101 12 [3,1,0,0,8,10,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400383 : Forces 13 101 14 [3,1,11,0,8,10,6,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400384 : Forces 13 101 14 [3,1,11,13,8,10,6,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step400385 : Forces 13 101 14 [3,1,11,0,8,10,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step400386 : Forces 13 101 14 [3,1,11,0,8,10,6,0,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step342221 : Forces 13 101 13 [3,1,11,0,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400385⟩, True.intro⟩, step400386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246160 : Forces 13 101 12 [3,1,11,0,8,10,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step342221
  decide +kernel

theorem step342222 : Forces 13 101 13 [3,1,0,11,8,10,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342223 : Forces 13 101 13 [3,1,12,11,8,10,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step342224 : Forces 13 101 13 [3,1,0,11,8,10,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342225 : Forces 13 101 13 [3,1,0,11,8,10,6,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step246161 : Forces 13 101 12 [3,1,0,11,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342224⟩, True.intro⟩, step342225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246162 : Forces 13 101 12 [3,1,0,0,8,10,6,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246163 : Forces 13 101 12 [3,1,0,0,8,10,6,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step161205 : Forces 13 101 11 [3,1,0,0,8,10,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246160⟩, step246161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246162⟩, True.intro⟩, step246163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246164 : Forces 13 101 12 [3,1,0,0,8,0,6,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step246165 : Forces 13 101 12 [3,1,11,0,8,0,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342226 : Forces 13 101 13 [3,1,0,11,8,0,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342227 : Forces 13 101 13 [3,1,12,11,8,0,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step342228 : Forces 13 101 13 [3,1,0,11,8,12,6,10,5,0,7,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step342229 : Forces 13 101 13 [3,1,0,11,8,0,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step246166 : Forces 13 101 12 [3,1,0,11,8,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342227⟩, True.intro⟩, True.intro⟩, step342228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342230 : Forces 13 101 13 [3,1,0,0,8,11,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342231 : Forces 13 101 13 [3,1,12,0,8,11,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step342232 : Forces 13 101 13 [3,1,0,12,8,11,6,10,5,0,7,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step342233 : Forces 13 101 13 [3,1,0,0,8,11,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step246167 : Forces 13 101 12 [3,1,0,0,8,11,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342231⟩, step342232⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246168 : Forces 13 101 12 [3,1,0,0,8,0,6,10,5,11,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161206 : Forces 13 101 11 [3,1,0,0,8,0,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step246164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246165⟩, step246166⟩, True.intro⟩, step246167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246169 : Forces 13 101 12 [3,1,0,0,8,0,6,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step246170 : Forces 13 101 12 [3,1,11,0,8,0,6,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step246171 : Forces 13 101 12 [3,1,0,11,8,0,6,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step246172 : Forces 13 101 12 [3,1,0,0,8,11,6,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step246173 : Forces 13 101 12 [3,1,0,0,8,0,6,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step161207 : Forces 13 101 11 [3,1,0,0,8,0,6,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step246169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246170⟩, step246171⟩, True.intro⟩, step246172⟩, True.intro⟩, step246173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96345 : Forces 13 101 10 [3,1,0,0,8,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161203⟩, step161204⟩, True.intro⟩, step161205⟩, True.intro⟩, step161206⟩, True.intro⟩, step161207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46984 : Forces 13 101 9 [3,1,0,0,8,0,6,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96345
  decide +kernel

theorem step161208 : Forces 13 101 11 [3,1,0,0,0,8,6,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step161209 : Forces 13 101 11 [3,1,10,0,0,8,6,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step246174 : Forces 13 101 12 [3,1,0,10,0,8,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step400387 : Forces 13 101 14 [3,1,11,10,0,8,6,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step400388 : Forces 13 101 14 [3,1,11,10,13,8,6,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step400389 : Forces 13 101 14 [3,1,11,10,0,8,6,13,5,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491e3148),(1666,p 0x294a)] ?_
  decide +kernel

theorem step400390 : Forces 13 101 14 [3,1,11,10,0,8,6,0,5,13,7,2] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step342234 : Forces 13 101 13 [3,1,11,10,0,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400388⟩, True.intro⟩, True.intro⟩, step400389⟩, True.intro⟩, step400390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246175 : Forces 13 101 12 [3,1,11,10,0,8,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step342234
  decide +kernel

theorem step342235 : Forces 13 101 13 [3,1,0,10,11,8,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342236 : Forces 13 101 13 [3,1,12,10,11,8,6,0,5,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step400391 : Forces 13 101 14 [3,1,0,10,11,8,6,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400392 : Forces 13 101 14 [3,1,13,10,11,8,6,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400393 : Forces 13 101 14 [3,1,0,10,11,8,6,12,5,13,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step342237 : Forces 13 101 13 [3,1,0,10,11,8,6,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step400391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400393⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342238 : Forces 13 101 13 [3,1,0,10,11,8,6,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step246176 : Forces 13 101 12 [3,1,0,10,11,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342237⟩, True.intro⟩, step342238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342239 : Forces 13 101 13 [3,1,0,10,0,8,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342240 : Forces 13 101 13 [3,1,12,10,0,8,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342241 : Forces 13 101 13 [3,1,0,10,12,8,6,11,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step342242 : Forces 13 101 13 [3,1,0,10,0,8,6,11,5,12,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246177 : Forces 13 101 12 [3,1,0,10,0,8,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step342239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342240⟩, True.intro⟩, step342241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246178 : Forces 13 101 12 [3,1,0,10,0,8,6,0,5,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step161210 : Forces 13 101 11 [3,1,0,10,0,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246175⟩, True.intro⟩, step246176⟩, True.intro⟩, True.intro⟩, step246177⟩, True.intro⟩, step246178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246179 : Forces 13 101 12 [3,1,0,0,10,8,6,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400394 : Forces 13 101 14 [3,1,11,0,10,8,6,0,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step400395 : Forces 13 101 14 [3,1,11,13,10,8,6,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step400396 : Forces 13 101 14 [3,1,11,0,10,8,6,13,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step400397 : Forces 13 101 14 [3,1,11,0,10,8,6,0,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step342243 : Forces 13 101 13 [3,1,11,0,10,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step400394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400396⟩, True.intro⟩, step400397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246180 : Forces 13 101 12 [3,1,11,0,10,8,6,0,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step342243
  decide +kernel

theorem step342244 : Forces 13 101 13 [3,1,0,11,10,8,6,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342245 : Forces 13 101 13 [3,1,12,11,10,8,6,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step342246 : Forces 13 101 13 [3,1,0,11,10,8,6,12,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step342247 : Forces 13 101 13 [3,1,0,11,10,8,6,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step246181 : Forces 13 101 12 [3,1,0,11,10,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step342244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342246⟩, True.intro⟩, step342247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342248 : Forces 13 101 13 [3,1,0,0,10,8,6,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342249 : Forces 13 101 13 [3,1,12,0,10,8,6,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342250 : Forces 13 101 13 [3,1,0,12,10,8,6,11,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step342251 : Forces 13 101 13 [3,1,0,0,10,8,6,11,5,12,7,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step246182 : Forces 13 101 12 [3,1,0,0,10,8,6,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step342248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342249⟩, step342250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246183 : Forces 13 101 12 [3,1,0,0,10,8,6,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step161211 : Forces 13 101 11 [3,1,0,0,10,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step246179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246180⟩, step246181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246182⟩, True.intro⟩, step246183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246184 : Forces 13 101 12 [3,1,0,0,0,8,6,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246185 : Forces 13 101 12 [3,1,11,0,0,8,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342252 : Forces 13 101 13 [3,1,0,11,0,8,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342253 : Forces 13 101 13 [3,1,12,11,0,8,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400398 : Forces 13 101 14 [3,1,0,11,12,8,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400399 : Forces 13 101 14 [3,1,13,11,12,8,6,10,5,0,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step400400 : Forces 13 101 14 [3,1,0,11,12,8,6,10,5,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step342254 : Forces 13 101 13 [3,1,0,11,12,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step400398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400399⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342255 : Forces 13 101 13 [3,1,0,11,0,8,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step246186 : Forces 13 101 12 [3,1,0,11,0,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342253⟩, True.intro⟩, step342254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342256 : Forces 13 101 13 [3,1,0,0,11,8,6,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342257 : Forces 13 101 13 [3,1,12,0,11,8,6,10,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400401 : Forces 13 101 14 [3,1,0,12,11,8,6,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400402 : Forces 13 101 14 [3,1,13,12,11,8,6,10,5,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step400403 : Forces 13 101 14 [3,1,0,12,11,8,6,10,5,13,7,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step342258 : Forces 13 101 13 [3,1,0,12,11,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step400401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400402⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342259 : Forces 13 101 13 [3,1,0,0,11,8,6,10,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step246187 : Forces 13 101 12 [3,1,0,0,11,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step342256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342257⟩, step342258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246188 : Forces 13 101 12 [3,1,0,0,0,8,6,10,5,11,7,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161212 : Forces 13 101 11 [3,1,0,0,0,8,6,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step246184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246185⟩, step246186⟩, step246187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161213 : Forces 13 101 11 [3,1,0,0,0,8,6,0,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step96346 : Forces 13 101 10 [3,1,0,0,0,8,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step161208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161209⟩, step161210⟩, step161211⟩, True.intro⟩, True.intro⟩, step161212⟩, True.intro⟩, step161213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46985 : Forces 13 101 9 [3,1,0,0,0,8,6,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96346
  decide +kernel

theorem step161214 : Forces 13 101 11 [3,1,0,0,0,0,6,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step161215 : Forces 13 101 11 [3,1,10,0,0,0,6,8,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step246189 : Forces 13 101 12 [3,1,0,10,0,0,6,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246190 : Forces 13 101 12 [3,1,11,10,0,0,6,8,5,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98a48a5207962948),(7142,p 0x1a294a)] ?_
  decide +kernel

theorem step246191 : Forces 13 101 12 [3,1,0,10,11,0,6,8,5,0,7,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step342260 : Forces 13 101 13 [3,1,0,10,0,11,6,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342261 : Forces 13 101 13 [3,1,12,10,0,11,6,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step342262 : Forces 13 101 13 [3,1,0,10,12,11,6,8,5,0,7,2] [] Required := by
  refine priced 40 [(1,p 0xc98a48c520528e34618828c2),(3,p 0xc98a48c520528e2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step342263 : Forces 13 101 13 [3,1,0,10,0,11,6,8,5,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step246192 : Forces 13 101 12 [3,1,0,10,0,11,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step342260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342261⟩, True.intro⟩, step342262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246193 : Forces 13 101 12 [3,1,0,10,0,0,6,8,5,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step161216 : Forces 13 101 11 [3,1,0,10,0,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step246189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246190⟩, True.intro⟩, step246191⟩, step246192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161217 : Forces 13 101 11 [3,1,0,0,10,0,6,8,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step161218 : Forces 13 101 11 [3,1,0,0,0,10,6,8,5,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c5205a8e4cf2c518828c2),(834,p 0x52942c91c318818c2)] ?_
  decide +kernel

theorem step161219 : Forces 13 101 11 [3,1,0,0,0,0,6,8,5,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step96347 : Forces 13 101 10 [3,1,0,0,0,0,6,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step161214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161215⟩, step161216⟩, step161217⟩, step161218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46986 : Forces 13 101 9 [3,1,0,0,0,0,6,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step96347
  decide +kernel

theorem step46987 : Forces 13 101 9 [3,1,0,0,0,0,6,0,5,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20490 : Forces 13 101 8 [3,1,0,0,0,0,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step46981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46982⟩, step46983⟩, step46984⟩, step46985⟩, True.intro⟩, step46986⟩, True.intro⟩, step46987⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
