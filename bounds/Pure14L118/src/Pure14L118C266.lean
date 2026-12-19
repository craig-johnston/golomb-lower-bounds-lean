import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28823 : Forces 14 118 11 [1,3,0,9,0,7,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250622394834518828c2),(2,p 0xdb6aaa4a0e21061e314824418820c2),(2,p 0x1b5534c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28824 : Forces 14 118 11 [1,3,10,9,0,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 10001 [(833,p 0xdb6aaa4a0e21061e3148),(834,p 0xdaeaa64a0e21061e3148),(833,p 0x5d54c8420294a),(833,p 0x175494a4294a),(834,p 0x2a4a52)] ?_
  decide +kernel

theorem step28825 : Forces 14 118 11 [1,3,0,9,10,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(106,p 0x6db6d5290712830941442083c618830c2),(639,p 0x6db6d5290712830841442082c518828c2),(319,p 0x36dae9928388418420a2c418820c2),(106,p 0x1b6d74c941c420c24418820c2),(319,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28826 : Forces 14 118 11 [1,3,0,9,0,7,5,10,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step53169 : Forces 14 118 12 [1,3,0,9,0,7,5,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53170 : Forces 14 118 12 [1,3,11,9,0,7,5,0,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a508420294a)] ?_
  decide +kernel

theorem step53171 : Forces 14 118 12 [1,3,0,9,11,7,5,0,10,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290714830941442083c618830c2),(769,p 0x2e5294),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step53172 : Forces 14 118 12 [1,3,0,9,0,7,5,11,10,0,0,6,2] [] Required := by
  refine priced 10000 [(87,p 0x36d9aa48b520528e29462641483c618830c2),(609,p 0xdb65a92294822394824418820c2),(695,p 0xdb6529229481e314824418820c2),(174,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step135820 : Forces 14 118 14 [1,3,0,9,0,7,5,0,10,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162358 : Forces 14 118 15 [1,3,13,9,0,7,5,0,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162359 : Forces 14 118 15 [1,3,13,9,14,7,5,0,10,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step162360 : Forces 14 118 15 [1,3,13,9,0,7,5,14,10,11,0,6,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step162361 : Forces 14 118 15 [1,3,13,9,0,7,5,0,10,11,14,6,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step135821 : Forces 14 118 14 [1,3,13,9,0,7,5,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step162358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162359⟩, True.intro⟩, True.intro⟩, step162360⟩, True.intro⟩, True.intro⟩, step162361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135822 : Forces 14 118 14 [1,3,0,9,13,7,5,0,10,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step162362 : Forces 14 118 15 [1,3,0,9,0,7,5,13,10,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step162363 : Forces 14 118 15 [1,3,14,9,0,7,5,13,10,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step162364 : Forces 14 118 15 [1,3,0,9,14,7,5,13,10,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step162365 : Forces 14 118 15 [1,3,0,9,0,7,5,13,10,11,14,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step135823 : Forces 14 118 14 [1,3,0,9,0,7,5,13,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step162362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162363⟩, True.intro⟩, step162364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135824 : Forces 14 118 14 [1,3,0,9,0,7,5,0,10,11,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92671 : Forces 14 118 13 [1,3,0,9,0,7,5,0,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step135820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135821⟩, True.intro⟩, step135822⟩, True.intro⟩, True.intro⟩, step135823⟩, True.intro⟩, True.intro⟩, step135824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53173 : Forces 14 118 12 [1,3,0,9,0,7,5,0,10,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92671
  decide +kernel

theorem step53174 : Forces 14 118 12 [1,3,0,9,0,7,5,0,10,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step28827 : Forces 14 118 11 [1,3,0,9,0,7,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step53169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53170⟩, True.intro⟩, step53171⟩, True.intro⟩, True.intro⟩, step53172⟩, True.intro⟩, step53173⟩, step53174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53175 : Forces 14 118 12 [1,3,0,9,0,7,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53176 : Forces 14 118 12 [1,3,11,9,0,7,5,0,0,10,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6cc5a8aa6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step53177 : Forces 14 118 12 [1,3,0,9,11,7,5,0,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step53178 : Forces 14 118 12 [1,3,0,9,0,7,5,11,0,10,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a04a4e252622394824418820c2),(834,p 0x366ad454a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step135825 : Forces 14 118 14 [1,3,0,9,0,7,5,0,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162366 : Forces 14 118 15 [1,3,13,9,0,7,5,0,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162367 : Forces 14 118 15 [1,3,13,9,14,7,5,0,11,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step162368 : Forces 14 118 15 [1,3,13,9,0,7,5,14,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 25 ?_
  decide +kernel

theorem step162369 : Forces 14 118 15 [1,3,13,9,0,7,5,0,11,10,14,6,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step135826 : Forces 14 118 14 [1,3,13,9,0,7,5,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step162366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162367⟩, True.intro⟩, True.intro⟩, step162368⟩, True.intro⟩, True.intro⟩, step162369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135827 : Forces 14 118 14 [1,3,0,9,13,7,5,0,11,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step162370 : Forces 14 118 15 [1,3,0,9,0,7,5,13,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step162371 : Forces 14 118 15 [1,3,14,9,0,7,5,13,11,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step162372 : Forces 14 118 15 [1,3,0,9,14,7,5,13,11,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step162373 : Forces 14 118 15 [1,3,0,9,0,7,5,13,11,10,14,6,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step135828 : Forces 14 118 14 [1,3,0,9,0,7,5,13,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step162370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162371⟩, True.intro⟩, step162372⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135829 : Forces 14 118 14 [1,3,0,9,0,7,5,0,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92672 : Forces 14 118 13 [1,3,0,9,0,7,5,0,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step135825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135826⟩, True.intro⟩, step135827⟩, True.intro⟩, True.intro⟩, step135828⟩, True.intro⟩, True.intro⟩, step135829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53179 : Forces 14 118 12 [1,3,0,9,0,7,5,0,11,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92672
  decide +kernel

theorem step53180 : Forces 14 118 12 [1,3,0,9,0,7,5,0,0,10,11,6,2] [] Required := by
  refine priced 10003 [(278,p 0xdaa520e250622394824418820c2),(278,p 0xbaa4a0e21061e394824418820c2),(833,p 0xba64a0e21061e394824418820c2),(278,p 0xba64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step28828 : Forces 14 118 11 [1,3,0,9,0,7,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step53175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53176⟩, True.intro⟩, step53177⟩, True.intro⟩, True.intro⟩, step53178⟩, step53179⟩, True.intro⟩, step53180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28829 : Forces 14 118 11 [1,3,0,9,0,7,5,0,0,0,10,6,2] [] Required := by
  refine priced 10002 [(417,p 0x36baa4a0e250622394824418820c2),(416,p 0x36ba64a0e25061e394824418820c2),(417,p 0x36ba64a0e21061e394824418820c2),(417,p 0x36aa64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step15372 : Forces 14 118 10 [1,3,0,9,0,7,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28824⟩, True.intro⟩, step28825⟩, True.intro⟩, True.intro⟩, step28826⟩, step28827⟩, step28828⟩, step28829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28830 : Forces 14 118 11 [1,3,0,0,9,7,5,0,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step28831 : Forces 14 118 11 [1,3,10,0,9,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c84202108)] ?_
  decide +kernel

theorem step28832 : Forces 14 118 11 [1,3,0,10,9,7,5,0,0,0,0,6,2] [] Required := by
  refine priced 10000 [(106,p 0x6db6d5290712830941442083c618830c2),(639,p 0x6db6d5290712830841442082c518828c2),(319,p 0x36dae9928388418420a2c418820c2),(106,p 0x1b6d74c941c420c24418820c2),(319,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28833 : Forces 14 118 11 [1,3,0,0,9,7,5,10,0,0,0,6,2] [] Required := by
  refine priced 10005 [(108,p 0x6db6cd4a06a4e2d261492933c718838c2),(537,p 0x36dae5250292712930f2c518828c2),(108,p 0x1b6d5292812938f24418820c2),(967,p 0xdaea92940b1c318818c2)] ?_
  decide +kernel

theorem step53181 : Forces 14 118 12 [1,3,0,0,9,7,5,0,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step53182 : Forces 14 118 12 [1,3,11,0,9,7,5,0,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step53183 : Forces 14 118 12 [1,3,0,11,9,7,5,0,10,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290714830941442083c618830c2),(769,p 0x2e5294),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step53184 : Forces 14 118 12 [1,3,0,0,9,7,5,11,10,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step53185 : Forces 14 118 12 [1,3,0,0,9,7,5,0,10,11,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step135830 : Forces 14 118 14 [1,3,0,0,9,7,5,0,10,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step135831 : Forces 14 118 14 [1,3,13,0,9,7,5,0,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162374 : Forces 14 118 15 [1,3,0,13,9,7,5,0,10,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162375 : Forces 14 118 15 [1,3,14,13,9,7,5,0,10,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162376 : Forces 14 118 15 [1,3,0,13,9,7,5,14,10,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step174403 : Forces 14 118 16 [1,3,0,13,9,7,5,0,10,14,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step174404 : Forces 14 118 16 [1,3,15,13,9,7,5,0,10,14,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174405 : Forces 14 118 16 [1,3,0,13,9,7,5,15,10,14,11,6,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step162377 : Forces 14 118 15 [1,3,0,13,9,7,5,0,10,14,11,6,2] [] Required := by
  refine splitGap ?_ step174403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135832 : Forces 14 118 14 [1,3,0,13,9,7,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step162374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162375⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162376⟩, True.intro⟩, step162377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135833 : Forces 14 118 14 [1,3,0,0,9,7,5,13,10,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step162378 : Forces 14 118 15 [1,3,0,0,9,7,5,0,10,13,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step162379 : Forces 14 118 15 [1,3,14,0,9,7,5,0,10,13,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162380 : Forces 14 118 15 [1,3,0,14,9,7,5,0,10,13,11,6,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step162381 : Forces 14 118 15 [1,3,0,0,9,7,5,14,10,13,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step135834 : Forces 14 118 14 [1,3,0,0,9,7,5,0,10,13,11,6,2] [] Required := by
  refine splitGap ?_ step162378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162379⟩, step162380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162381⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92673 : Forces 14 118 13 [1,3,0,0,9,7,5,0,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step135830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135831⟩, step135832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135833⟩, True.intro⟩, step135834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53186 : Forces 14 118 12 [1,3,0,0,9,7,5,0,10,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step92673
  decide +kernel

theorem step28834 : Forces 14 118 11 [1,3,0,0,9,7,5,0,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step53181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53182⟩, step53183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53184⟩, True.intro⟩, step53185⟩, step53186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53187 : Forces 14 118 12 [1,3,0,0,9,7,5,0,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step53188 : Forces 14 118 12 [1,3,11,0,9,7,5,0,0,10,0,6,2] [] Required := by
  refine priced 5000 [(263,p 0x366ad46d5290712830841478e41862083102),(439,p 0xd96b51544841c2108),(877,p 0x16b59344841c2108)] ?_
  decide +kernel

theorem step53189 : Forces 14 118 12 [1,3,0,11,9,7,5,0,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36a948389418420a2c518828c2),(1,p 0x1b356a2ea928388418420a2c418820c2)] ?_
  decide +kernel

theorem step53190 : Forces 14 118 12 [1,3,0,0,9,7,5,11,0,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step53191 : Forces 14 118 12 [1,3,0,0,9,7,5,0,11,10,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step53192 : Forces 14 118 12 [1,3,0,0,9,7,5,0,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step28835 : Forces 14 118 11 [1,3,0,0,9,7,5,0,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step53187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53188⟩, step53189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53190⟩, step53191⟩, True.intro⟩, step53192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28836 : Forces 14 118 11 [1,3,0,0,9,7,5,0,0,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step15373 : Forces 14 118 10 [1,3,0,0,9,7,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28831⟩, step28832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28833⟩, step28834⟩, step28835⟩, step28836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15374 : Forces 14 118 10 [1,3,0,0,0,7,5,9,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step28837 : Forces 14 118 11 [1,3,0,0,0,7,5,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step28838 : Forces 14 118 11 [1,3,10,0,0,7,5,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step53193 : Forces 14 118 12 [1,3,0,10,0,7,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step53194 : Forces 14 118 12 [1,3,11,10,0,7,5,0,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a508420294a)] ?_
  decide +kernel

theorem step135835 : Forces 14 118 14 [1,3,0,10,11,7,5,0,9,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135836 : Forces 14 118 14 [1,3,13,10,11,7,5,0,9,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step135837 : Forces 14 118 14 [1,3,0,10,11,7,5,13,9,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step135838 : Forces 14 118 14 [1,3,0,10,11,7,5,0,9,13,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab497290714830941442083c618830c2)] ?_
  decide +kernel

theorem step135839 : Forces 14 118 14 [1,3,0,10,11,7,5,0,9,0,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step92674 : Forces 14 118 13 [1,3,0,10,11,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step135835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135837⟩, True.intro⟩, step135838⟩, step135839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53195 : Forces 14 118 12 [1,3,0,10,11,7,5,0,9,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92674
  decide +kernel

theorem step53196 : Forces 14 118 12 [1,3,0,10,0,7,5,11,9,0,0,6,2] [] Required := by
  refine priced 10000 [(87,p 0x36d9aa48b520528e29462641483c618830c2),(609,p 0xdb65a92294822394824418820c2),(695,p 0xdb6529229481e314824418820c2),(174,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step135840 : Forces 14 118 14 [1,3,0,10,0,7,5,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162382 : Forces 14 118 15 [1,3,13,10,0,7,5,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162383 : Forces 14 118 15 [1,3,13,10,14,7,5,0,9,11,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step162384 : Forces 14 118 15 [1,3,13,10,0,7,5,14,9,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step162385 : Forces 14 118 15 [1,3,13,10,0,7,5,0,9,11,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step135841 : Forces 14 118 14 [1,3,13,10,0,7,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step162382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162383⟩, True.intro⟩, True.intro⟩, step162384⟩, True.intro⟩, True.intro⟩, step162385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135842 : Forces 14 118 14 [1,3,0,10,13,7,5,0,9,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step162386 : Forces 14 118 15 [1,3,0,10,0,7,5,13,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step162387 : Forces 14 118 15 [1,3,14,10,0,7,5,13,9,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step162388 : Forces 14 118 15 [1,3,0,10,14,7,5,13,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step162389 : Forces 14 118 15 [1,3,0,10,0,7,5,13,9,11,14,6,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step135843 : Forces 14 118 14 [1,3,0,10,0,7,5,13,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step162386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162387⟩, True.intro⟩, step162388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162390 : Forces 14 118 15 [1,3,0,10,0,7,5,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162391 : Forces 14 118 15 [1,3,14,10,0,7,5,0,9,11,13,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step162392 : Forces 14 118 15 [1,3,0,10,14,7,5,0,9,11,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step162393 : Forces 14 118 15 [1,3,0,10,0,7,5,14,9,11,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step135844 : Forces 14 118 14 [1,3,0,10,0,7,5,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step162390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162391⟩, True.intro⟩, step162392⟩, True.intro⟩, True.intro⟩, step162393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92675 : Forces 14 118 13 [1,3,0,10,0,7,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step135840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135841⟩, True.intro⟩, step135842⟩, True.intro⟩, True.intro⟩, step135843⟩, True.intro⟩, True.intro⟩, step135844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53197 : Forces 14 118 12 [1,3,0,10,0,7,5,0,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92675
  decide +kernel

theorem step135845 : Forces 14 118 14 [1,3,0,10,0,7,5,0,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135846 : Forces 14 118 14 [1,3,13,10,0,7,5,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162394 : Forces 14 118 15 [1,3,0,10,13,7,5,0,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162395 : Forces 14 118 15 [1,3,14,10,13,7,5,0,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162396 : Forces 14 118 15 [1,3,0,10,13,7,5,14,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step162397 : Forces 14 118 15 [1,3,0,10,13,7,5,0,9,14,11,6,2] [] Required := by
  refine collision 4 7 9 11 25 ?_
  decide +kernel

theorem step135847 : Forces 14 118 14 [1,3,0,10,13,7,5,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step162394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162396⟩, True.intro⟩, step162397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162398 : Forces 14 118 15 [1,3,0,10,0,7,5,13,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162399 : Forces 14 118 15 [1,3,14,10,0,7,5,13,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174406 : Forces 14 118 16 [1,3,0,10,14,7,5,13,9,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174407 : Forces 14 118 16 [1,3,15,10,14,7,5,13,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174408 : Forces 14 118 16 [1,3,0,10,14,7,5,13,9,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step162400 : Forces 14 118 15 [1,3,0,10,14,7,5,13,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step174406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162401 : Forces 14 118 15 [1,3,0,10,0,7,5,13,9,14,11,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step135848 : Forces 14 118 14 [1,3,0,10,0,7,5,13,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step162398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162399⟩, True.intro⟩, step162400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162401⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135849 : Forces 14 118 14 [1,3,0,10,0,7,5,0,9,13,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step92676 : Forces 14 118 13 [1,3,0,10,0,7,5,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step135845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135846⟩, True.intro⟩, step135847⟩, True.intro⟩, True.intro⟩, step135848⟩, True.intro⟩, step135849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53198 : Forces 14 118 12 [1,3,0,10,0,7,5,0,9,0,11,6,2] [] Required := by
  refine advance 5 7 ?_ step92676
  decide +kernel

theorem step28839 : Forces 14 118 11 [1,3,0,10,0,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53194⟩, True.intro⟩, step53195⟩, True.intro⟩, True.intro⟩, step53196⟩, True.intro⟩, step53197⟩, step53198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53199 : Forces 14 118 12 [1,3,0,0,10,7,5,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step53200 : Forces 14 118 12 [1,3,11,0,10,7,5,0,9,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x36d9aa495290712830941478e41862083102),(1,p 0xdaa529244841c2108),(1,p 0xb94a5084202108),(3,p 0x5ca5284210)] ?_
  decide +kernel

theorem step53201 : Forces 14 118 12 [1,3,0,11,10,7,5,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290714830941442083c618830c2),(769,p 0x2e5294),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step53202 : Forces 14 118 12 [1,3,0,0,10,7,5,11,9,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step135850 : Forces 14 118 14 [1,3,0,0,10,7,5,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step135851 : Forces 14 118 14 [1,3,13,0,10,7,5,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step135852 : Forces 14 118 14 [1,3,0,13,10,7,5,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step135853 : Forces 14 118 14 [1,3,0,0,10,7,5,13,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step162402 : Forces 14 118 15 [1,3,0,0,10,7,5,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step162403 : Forces 14 118 15 [1,3,14,0,10,7,5,0,9,11,13,6,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step162404 : Forces 14 118 15 [1,3,0,14,10,7,5,0,9,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step162405 : Forces 14 118 15 [1,3,0,0,10,7,5,14,9,11,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step135854 : Forces 14 118 14 [1,3,0,0,10,7,5,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step162402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162403⟩, step162404⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92677 : Forces 14 118 13 [1,3,0,0,10,7,5,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step135850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135851⟩, step135852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135853⟩, True.intro⟩, True.intro⟩, step135854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53203 : Forces 14 118 12 [1,3,0,0,10,7,5,0,9,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92677
  decide +kernel

theorem step53204 : Forces 14 118 12 [1,3,0,0,10,7,5,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step28840 : Forces 14 118 11 [1,3,0,0,10,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53200⟩, step53201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53202⟩, True.intro⟩, step53203⟩, step53204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28841 : Forces 14 118 11 [1,3,0,0,0,7,5,10,9,0,0,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb524529044d24418820c2),(556,p 0x1b5ca524529044d24418820c2)] ?_
  decide +kernel

theorem step53205 : Forces 14 118 12 [1,3,0,0,0,7,5,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step53206 : Forces 14 118 12 [1,3,11,0,0,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step135855 : Forces 14 118 14 [1,3,0,11,0,7,5,0,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step162406 : Forces 14 118 15 [1,3,13,11,0,7,5,0,9,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step162407 : Forces 14 118 15 [1,3,13,11,14,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step162408 : Forces 14 118 15 [1,3,13,11,0,7,5,14,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162409 : Forces 14 118 15 [1,3,13,11,0,7,5,0,9,10,14,6,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step135856 : Forces 14 118 14 [1,3,13,11,0,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step162406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162407⟩, True.intro⟩, True.intro⟩, step162408⟩, True.intro⟩, True.intro⟩, step162409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135857 : Forces 14 118 14 [1,3,0,11,13,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step135858 : Forces 14 118 14 [1,3,0,11,0,7,5,13,9,10,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x366ad42d692239482c418820c2),(715,p 0x366ad42d691e394824418820c2)] ?_
  decide +kernel

theorem step135859 : Forces 14 118 14 [1,3,0,11,0,7,5,0,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step92678 : Forces 14 118 13 [1,3,0,11,0,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step135855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135856⟩, True.intro⟩, step135857⟩, True.intro⟩, True.intro⟩, step135858⟩, True.intro⟩, True.intro⟩, step135859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53207 : Forces 14 118 12 [1,3,0,11,0,7,5,0,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92678
  decide +kernel

theorem step135860 : Forces 14 118 14 [1,3,0,0,11,7,5,0,9,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step162410 : Forces 14 118 15 [1,3,13,0,11,7,5,0,9,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step162411 : Forces 14 118 15 [1,3,13,14,11,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step162412 : Forces 14 118 15 [1,3,13,0,11,7,5,14,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step174409 : Forces 14 118 16 [1,3,13,0,11,7,5,0,9,10,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step174410 : Forces 14 118 16 [1,3,13,15,11,7,5,0,9,10,14,6,2] [] Required := by
  refine collision 0 4 9 13 32 ?_
  decide +kernel

theorem step174411 : Forces 14 118 16 [1,3,13,0,11,7,5,15,9,10,14,6,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step162413 : Forces 14 118 15 [1,3,13,0,11,7,5,0,9,10,14,6,2] [] Required := by
  refine splitGap ?_ step174409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174411⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135861 : Forces 14 118 14 [1,3,13,0,11,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step162410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162412⟩, True.intro⟩, True.intro⟩, step162413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135862 : Forces 14 118 14 [1,3,0,13,11,7,5,0,9,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step135863 : Forces 14 118 14 [1,3,0,0,11,7,5,13,9,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step135864 : Forces 14 118 14 [1,3,0,0,11,7,5,0,9,10,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step92679 : Forces 14 118 13 [1,3,0,0,11,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step135860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135861⟩, step135862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135863⟩, True.intro⟩, True.intro⟩, step135864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53208 : Forces 14 118 12 [1,3,0,0,11,7,5,0,9,10,0,6,2] [] Required := by
  refine advance 5 7 ?_ step92679
  decide +kernel

theorem step53209 : Forces 14 118 12 [1,3,0,0,0,7,5,11,9,10,0,6,2] [] Required := by
  refine priced 10002 [(500,p 0xd9ab50d5a45ad04cf34518828c2),(667,p 0x6cd5a85ad23cd24418820c2),(333,p 0x5ad63491c318818c2)] ?_
  decide +kernel

theorem step53210 : Forces 14 118 12 [1,3,0,0,0,7,5,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step28842 : Forces 14 118 11 [1,3,0,0,0,7,5,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step53205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53206⟩, step53207⟩, step53208⟩, True.intro⟩, True.intro⟩, step53209⟩, True.intro⟩, True.intro⟩, step53210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53211 : Forces 14 118 12 [1,3,0,0,0,7,5,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step53212 : Forces 14 118 12 [1,3,11,0,0,7,5,0,9,0,10,6,2] [] Required := by
  refine priced 5000 [(769,p 0x1b2d49264a0e21061e68841842082102),(385,p 0x14a51321071a2108)] ?_
  decide +kernel

theorem step135865 : Forces 14 118 14 [1,3,0,11,0,7,5,0,9,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step135866 : Forces 14 118 14 [1,3,13,11,0,7,5,0,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step162414 : Forces 14 118 15 [1,3,0,11,13,7,5,0,9,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step162415 : Forces 14 118 15 [1,3,14,11,13,7,5,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174412 : Forces 14 118 16 [1,3,0,11,13,7,5,14,9,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174413 : Forces 14 118 16 [1,3,15,11,13,7,5,14,9,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174414 : Forces 14 118 16 [1,3,0,11,13,7,5,14,9,15,10,6,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step162416 : Forces 14 118 15 [1,3,0,11,13,7,5,14,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step174412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162417 : Forces 14 118 15 [1,3,0,11,13,7,5,0,9,14,10,6,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step135867 : Forces 14 118 14 [1,3,0,11,13,7,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step162414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162416⟩, True.intro⟩, step162417⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135868 : Forces 14 118 14 [1,3,0,11,0,7,5,13,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step135869 : Forces 14 118 14 [1,3,0,11,0,7,5,0,9,13,10,6,2] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step92680 : Forces 14 118 13 [1,3,0,11,0,7,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step135865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135866⟩, True.intro⟩, step135867⟩, True.intro⟩, True.intro⟩, step135868⟩, True.intro⟩, step135869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53213 : Forces 14 118 12 [1,3,0,11,0,7,5,0,9,0,10,6,2] [] Required := by
  refine advance 5 7 ?_ step92680
  decide +kernel

theorem step53214 : Forces 14 118 12 [1,3,0,0,11,7,5,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step53215 : Forces 14 118 12 [1,3,0,0,0,7,5,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step53216 : Forces 14 118 12 [1,3,0,0,0,7,5,0,9,11,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step28843 : Forces 14 118 11 [1,3,0,0,0,7,5,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step53211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53212⟩, step53213⟩, step53214⟩, True.intro⟩, True.intro⟩, step53215⟩, True.intro⟩, step53216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15375 : Forces 14 118 10 [1,3,0,0,0,7,5,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28838⟩, step28839⟩, step28840⟩, True.intro⟩, True.intro⟩, step28841⟩, True.intro⟩, step28842⟩, step28843⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
