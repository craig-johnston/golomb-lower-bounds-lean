import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33202 : Forces 13 101 9 [1,3,0,0,0,6,0,7,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33203 : Forces 13 101 9 [1,3,8,0,0,6,0,7,5,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step71305 : Forces 13 101 10 [1,3,0,8,0,6,0,7,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71306 : Forces 13 101 10 [1,3,9,8,0,6,0,7,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step71307 : Forces 13 101 10 [1,3,0,8,9,6,0,7,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step71308 : Forces 13 101 10 [1,3,0,8,0,6,9,7,5,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step71309 : Forces 13 101 10 [1,3,0,8,0,6,0,7,5,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step129395 : Forces 13 101 11 [1,3,0,8,0,6,0,7,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step437069 : Forces 13 101 16 [1,3,10,8,0,6,0,7,5,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step437070 : Forces 13 101 16 [1,3,10,8,15,6,0,7,5,0,9,2] [] Required := by
  refine collision 1 4 4 6 21 ?_
  decide +kernel

theorem step437071 : Forces 13 101 16 [1,3,10,8,0,6,15,7,5,0,9,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step437072 : Forces 13 101 16 [1,3,10,8,0,6,0,7,5,15,9,2] [] Required := by
  refine priced 5 [(1,p 0x1320e61a3148)] ?_
  decide +kernel

theorem step415967 : Forces 13 101 15 [1,3,10,8,0,6,0,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step437069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437070⟩, True.intro⟩, step437071⟩, True.intro⟩, True.intro⟩, step437072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372810 : Forces 13 101 14 [1,3,10,8,0,6,0,7,5,0,9,2] [] Required := by
  refine advance 0 3 ?_ step415967
  decide +kernel

theorem step295052 : Forces 13 101 13 [1,3,10,8,0,6,0,7,5,0,9,2] [] Required := by
  refine advance 1 3 ?_ step372810
  decide +kernel

theorem step204203 : Forces 13 101 12 [1,3,10,8,0,6,0,7,5,0,9,2] [] Required := by
  refine advance 7 9 ?_ step295052
  decide +kernel

theorem step129396 : Forces 13 101 11 [1,3,10,8,0,6,0,7,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204203
  decide +kernel

theorem step372811 : Forces 13 101 14 [1,3,0,8,10,6,0,7,5,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372812 : Forces 13 101 14 [1,3,13,8,10,6,0,7,5,0,9,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step372813 : Forces 13 101 14 [1,3,0,8,10,6,13,7,5,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step372814 : Forces 13 101 14 [1,3,0,8,10,6,0,7,5,13,9,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step295053 : Forces 13 101 13 [1,3,0,8,10,6,0,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step372811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372813⟩, True.intro⟩, True.intro⟩, step372814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204204 : Forces 13 101 12 [1,3,0,8,10,6,0,7,5,0,9,2] [] Required := by
  refine advance 7 9 ?_ step295053
  decide +kernel

theorem step129397 : Forces 13 101 11 [1,3,0,8,10,6,0,7,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204204
  decide +kernel

theorem step372815 : Forces 13 101 14 [1,3,0,8,0,6,10,7,5,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372816 : Forces 13 101 14 [1,3,13,8,0,6,10,7,5,0,9,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step372817 : Forces 13 101 14 [1,3,0,8,13,6,10,7,5,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step372818 : Forces 13 101 14 [1,3,0,8,0,6,10,7,5,13,9,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step295054 : Forces 13 101 13 [1,3,0,8,0,6,10,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step372815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372816⟩, True.intro⟩, step372817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204205 : Forces 13 101 12 [1,3,0,8,0,6,10,7,5,0,9,2] [] Required := by
  refine advance 7 9 ?_ step295054
  decide +kernel

theorem step129398 : Forces 13 101 11 [1,3,0,8,0,6,10,7,5,0,9,2] [] Required := by
  refine advance 10 12 ?_ step204205
  decide +kernel

theorem step129399 : Forces 13 101 11 [1,3,0,8,0,6,0,7,5,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step71310 : Forces 13 101 10 [1,3,0,8,0,6,0,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step129395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129396⟩, True.intro⟩, step129397⟩, True.intro⟩, step129398⟩, True.intro⟩, True.intro⟩, step129399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33204 : Forces 13 101 9 [1,3,0,8,0,6,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step71305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71306⟩, True.intro⟩, step71307⟩, True.intro⟩, step71308⟩, True.intro⟩, True.intro⟩, step71309⟩, step71310⟩, True.intro⟩
  decide +kernel

theorem step71311 : Forces 13 101 10 [1,3,0,0,8,6,0,7,5,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step71312 : Forces 13 101 10 [1,3,9,0,8,6,0,7,5,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step71313 : Forces 13 101 10 [1,3,0,9,8,6,0,7,5,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step71314 : Forces 13 101 10 [1,3,0,0,8,6,9,7,5,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step71315 : Forces 13 101 10 [1,3,0,0,8,6,0,7,5,9,0,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step129400 : Forces 13 101 11 [1,3,0,0,8,6,0,7,5,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step129401 : Forces 13 101 11 [1,3,10,0,8,6,0,7,5,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step129402 : Forces 13 101 11 [1,3,0,10,8,6,0,7,5,0,9,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520a92730839439c834618830c2),(1111,p 0x5294)] ?_
  decide +kernel

theorem step129403 : Forces 13 101 11 [1,3,0,0,8,6,10,7,5,0,9,2] [] Required := by
  refine priced 10001 [(723,p 0x326292314814a38f34518828c2),(241,p 0x326292314814a38d2c418820c2),(361,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step129404 : Forces 13 101 11 [1,3,0,0,8,6,0,7,5,10,9,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step71316 : Forces 13 101 10 [1,3,0,0,8,6,0,7,5,0,9,2] [] Required := by
  refine splitGap ?_ step129400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129401⟩, step129402⟩, True.intro⟩, True.intro⟩, step129403⟩, True.intro⟩, True.intro⟩, step129404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33205 : Forces 13 101 9 [1,3,0,0,8,6,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step71311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71312⟩, step71313⟩, True.intro⟩, True.intro⟩, step71314⟩, True.intro⟩, True.intro⟩, step71315⟩, step71316⟩, True.intro⟩
  decide +kernel

theorem step33206 : Forces 13 101 9 [1,3,0,0,0,6,8,7,5,0,0,2] [] Required := by
  refine priced 10000 [(230,p 0x659314918a40c51c528c4d334618830c2),(460,p 0x1964c524529044d24418820c2),(574,p 0x1964b52452903cd24418820c2),(345,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step33207 : Forces 13 101 9 [1,3,0,0,0,6,0,7,5,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step71317 : Forces 13 101 10 [1,3,0,0,0,6,0,7,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step71318 : Forces 13 101 10 [1,3,9,0,0,6,0,7,5,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step204206 : Forces 13 101 12 [1,3,0,9,0,6,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372819 : Forces 13 101 14 [1,3,11,9,0,6,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446130 : Forces 13 101 17 [1,3,11,9,13,6,0,7,5,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446131 : Forces 13 101 17 [1,3,11,9,13,6,16,7,5,0,8,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step446132 : Forces 13 101 17 [1,3,11,9,13,6,0,7,5,16,8,2] [] Required := by
  refine collision 0 4 9 11 24 ?_
  decide +kernel

theorem step437073 : Forces 13 101 16 [1,3,11,9,13,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step446130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446131⟩, True.intro⟩, True.intro⟩, step446132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415968 : Forces 13 101 15 [1,3,11,9,13,6,0,7,5,0,8,2] [] Required := by
  refine advance 0 3 ?_ step437073
  decide +kernel

theorem step372820 : Forces 13 101 14 [1,3,11,9,13,6,0,7,5,0,8,2] [] Required := by
  refine advance 1 3 ?_ step415968
  decide +kernel

theorem step372821 : Forces 13 101 14 [1,3,11,9,0,6,13,7,5,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step372822 : Forces 13 101 14 [1,3,11,9,0,6,0,7,5,13,8,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step295055 : Forces 13 101 13 [1,3,11,9,0,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372820⟩, True.intro⟩, step372821⟩, True.intro⟩, True.intro⟩, step372822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204207 : Forces 13 101 12 [1,3,11,9,0,6,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295055
  decide +kernel

theorem step372823 : Forces 13 101 14 [1,3,0,9,11,6,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372824 : Forces 13 101 14 [1,3,13,9,11,6,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step372825 : Forces 13 101 14 [1,3,0,9,11,6,13,7,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step372826 : Forces 13 101 14 [1,3,0,9,11,6,0,7,5,13,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step295056 : Forces 13 101 13 [1,3,0,9,11,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372825⟩, True.intro⟩, True.intro⟩, step372826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204208 : Forces 13 101 12 [1,3,0,9,11,6,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295056
  decide +kernel

theorem step372827 : Forces 13 101 14 [1,3,0,9,0,6,11,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372828 : Forces 13 101 14 [1,3,13,9,0,6,11,7,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step415969 : Forces 13 101 15 [1,3,0,9,13,6,11,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415970 : Forces 13 101 15 [1,3,14,9,13,6,11,7,5,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step415971 : Forces 13 101 15 [1,3,0,9,13,6,11,7,5,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step372829 : Forces 13 101 14 [1,3,0,9,13,6,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372830 : Forces 13 101 14 [1,3,0,9,0,6,11,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295057 : Forces 13 101 13 [1,3,0,9,0,6,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372828⟩, True.intro⟩, step372829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204209 : Forces 13 101 12 [1,3,0,9,0,6,11,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295057
  decide +kernel

theorem step204210 : Forces 13 101 12 [1,3,0,9,0,6,0,7,5,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129405 : Forces 13 101 11 [1,3,0,9,0,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step204206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204207⟩, True.intro⟩, step204208⟩, True.intro⟩, step204209⟩, True.intro⟩, True.intro⟩, step204210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71319 : Forces 13 101 10 [1,3,0,9,0,6,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129405
  decide +kernel

theorem step204211 : Forces 13 101 12 [1,3,0,0,9,6,0,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204212 : Forces 13 101 12 [1,3,11,0,9,6,0,7,5,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step372831 : Forces 13 101 14 [1,3,0,11,9,6,0,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372832 : Forces 13 101 14 [1,3,13,11,9,6,0,7,5,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step372833 : Forces 13 101 14 [1,3,0,11,9,6,13,7,5,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step372834 : Forces 13 101 14 [1,3,0,11,9,6,0,7,5,13,8,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step295058 : Forces 13 101 13 [1,3,0,11,9,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372833⟩, True.intro⟩, True.intro⟩, step372834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204213 : Forces 13 101 12 [1,3,0,11,9,6,0,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295058
  decide +kernel

theorem step372835 : Forces 13 101 14 [1,3,0,0,9,6,11,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372836 : Forces 13 101 14 [1,3,13,0,9,6,11,7,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step372837 : Forces 13 101 14 [1,3,0,13,9,6,11,7,5,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step372838 : Forces 13 101 14 [1,3,0,0,9,6,11,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step295059 : Forces 13 101 13 [1,3,0,0,9,6,11,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372836⟩, step372837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204214 : Forces 13 101 12 [1,3,0,0,9,6,11,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295059
  decide +kernel

theorem step204215 : Forces 13 101 12 [1,3,0,0,9,6,0,7,5,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step129406 : Forces 13 101 11 [1,3,0,0,9,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step204211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204212⟩, step204213⟩, True.intro⟩, True.intro⟩, step204214⟩, True.intro⟩, True.intro⟩, step204215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71320 : Forces 13 101 10 [1,3,0,0,9,6,0,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129406
  decide +kernel

theorem step204216 : Forces 13 101 12 [1,3,0,0,0,6,9,7,5,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204217 : Forces 13 101 12 [1,3,11,0,0,6,9,7,5,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step372839 : Forces 13 101 14 [1,3,0,11,0,6,9,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372840 : Forces 13 101 14 [1,3,13,11,0,6,9,7,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step415972 : Forces 13 101 15 [1,3,0,11,13,6,9,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415973 : Forces 13 101 15 [1,3,14,11,13,6,9,7,5,0,8,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step415974 : Forces 13 101 15 [1,3,0,11,13,6,9,7,5,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step372841 : Forces 13 101 14 [1,3,0,11,13,6,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372842 : Forces 13 101 14 [1,3,0,11,0,6,9,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step295060 : Forces 13 101 13 [1,3,0,11,0,6,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372840⟩, True.intro⟩, step372841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204218 : Forces 13 101 12 [1,3,0,11,0,6,9,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295060
  decide +kernel

theorem step372843 : Forces 13 101 14 [1,3,0,0,11,6,9,7,5,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372844 : Forces 13 101 14 [1,3,13,0,11,6,9,7,5,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step415975 : Forces 13 101 15 [1,3,0,13,11,6,9,7,5,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415976 : Forces 13 101 15 [1,3,14,13,11,6,9,7,5,0,8,2] [] Required := by
  refine collision 2 4 5 9 27 ?_
  decide +kernel

theorem step415977 : Forces 13 101 15 [1,3,0,13,11,6,9,7,5,14,8,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step372845 : Forces 13 101 14 [1,3,0,13,11,6,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step415975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372846 : Forces 13 101 14 [1,3,0,0,11,6,9,7,5,13,8,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step295061 : Forces 13 101 13 [1,3,0,0,11,6,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step372843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372844⟩, step372845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204219 : Forces 13 101 12 [1,3,0,0,11,6,9,7,5,0,8,2] [] Required := by
  refine advance 7 9 ?_ step295061
  decide +kernel

theorem step204220 : Forces 13 101 12 [1,3,0,0,0,6,9,7,5,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step129407 : Forces 13 101 11 [1,3,0,0,0,6,9,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step204216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204217⟩, step204218⟩, step204219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71321 : Forces 13 101 10 [1,3,0,0,0,6,9,7,5,0,8,2] [] Required := by
  refine advance 10 12 ?_ step129407
  decide +kernel

theorem step71322 : Forces 13 101 10 [1,3,0,0,0,6,0,7,5,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33208 : Forces 13 101 9 [1,3,0,0,0,6,0,7,5,0,8,2] [] Required := by
  refine splitGap ?_ step71317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71318⟩, step71319⟩, step71320⟩, True.intro⟩, step71321⟩, True.intro⟩, True.intro⟩, step71322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14664 : Forces 13 101 8 [1,3,0,0,0,6,0,7,5,0,0,2] [] Required := by
  refine splitGap ?_ step33202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33203⟩, step33204⟩, step33205⟩, True.intro⟩, step33206⟩, True.intro⟩, True.intro⟩, step33207⟩, step33208⟩, True.intro⟩
  decide +kernel

theorem step33209 : Forces 13 101 9 [1,3,0,0,0,6,0,0,5,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step33210 : Forces 13 101 9 [1,3,8,0,0,6,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step71323 : Forces 13 101 10 [1,3,0,8,0,6,0,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71324 : Forces 13 101 10 [1,3,9,8,0,6,0,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129408 : Forces 13 101 11 [1,3,0,8,9,6,0,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129409 : Forces 13 101 11 [1,3,10,8,9,6,0,0,5,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step204221 : Forces 13 101 12 [1,3,0,8,9,6,10,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204222 : Forces 13 101 12 [1,3,11,8,9,6,10,0,5,7,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step204223 : Forces 13 101 12 [1,3,0,8,9,6,10,11,5,7,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step204224 : Forces 13 101 12 [1,3,0,8,9,6,10,0,5,7,11,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step129410 : Forces 13 101 11 [1,3,0,8,9,6,10,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204223⟩, True.intro⟩, True.intro⟩, step204224⟩, True.intro⟩
  decide +kernel

theorem step129411 : Forces 13 101 11 [1,3,0,8,9,6,0,10,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129412 : Forces 13 101 11 [1,3,0,8,9,6,0,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71325 : Forces 13 101 10 [1,3,0,8,9,6,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129410⟩, step129411⟩, True.intro⟩, True.intro⟩, step129412⟩, True.intro⟩
  decide +kernel

theorem step71326 : Forces 13 101 10 [1,3,0,8,0,6,9,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71327 : Forces 13 101 10 [1,3,0,8,0,6,0,9,5,7,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step129413 : Forces 13 101 11 [1,3,0,8,0,6,0,0,5,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step129414 : Forces 13 101 11 [1,3,10,8,0,6,0,0,5,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step129415 : Forces 13 101 11 [1,3,0,8,10,6,0,0,5,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step129416 : Forces 13 101 11 [1,3,0,8,0,6,10,0,5,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step129417 : Forces 13 101 11 [1,3,0,8,0,6,0,10,5,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71328 : Forces 13 101 10 [1,3,0,8,0,6,0,0,5,7,9,2] [] Required := by
  refine splitGap ?_ step129413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129414⟩, True.intro⟩, step129415⟩, True.intro⟩, step129416⟩, step129417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33211 : Forces 13 101 9 [1,3,0,8,0,6,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71324⟩, True.intro⟩, step71325⟩, True.intro⟩, step71326⟩, step71327⟩, True.intro⟩, True.intro⟩, step71328⟩, True.intro⟩
  decide +kernel

theorem step71329 : Forces 13 101 10 [1,3,0,0,8,6,0,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step71330 : Forces 13 101 10 [1,3,9,0,8,6,0,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step129418 : Forces 13 101 11 [1,3,0,9,8,6,0,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129419 : Forces 13 101 11 [1,3,10,9,8,6,0,0,5,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step204225 : Forces 13 101 12 [1,3,0,9,8,6,10,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204226 : Forces 13 101 12 [1,3,11,9,8,6,10,0,5,7,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step204227 : Forces 13 101 12 [1,3,0,9,8,6,10,11,5,7,0,2] [] Required := by
  refine collision 3 6 7 10 23 ?_
  decide +kernel

theorem step204228 : Forces 13 101 12 [1,3,0,9,8,6,10,0,5,7,11,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step129420 : Forces 13 101 11 [1,3,0,9,8,6,10,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204227⟩, True.intro⟩, True.intro⟩, step204228⟩, True.intro⟩
  decide +kernel

theorem step129421 : Forces 13 101 11 [1,3,0,9,8,6,0,10,5,7,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a18b48c5a0a94730939439c834618830c2),(833,p 0xc98b50c5a462d04c839839ca24418820c2)] ?_
  decide +kernel

theorem step129422 : Forces 13 101 11 [1,3,0,9,8,6,0,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71331 : Forces 13 101 10 [1,3,0,9,8,6,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129420⟩, step129421⟩, True.intro⟩, True.intro⟩, step129422⟩, True.intro⟩
  decide +kernel

theorem step129423 : Forces 13 101 11 [1,3,0,0,8,6,9,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129424 : Forces 13 101 11 [1,3,10,0,8,6,9,0,5,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step204229 : Forces 13 101 12 [1,3,0,10,8,6,9,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204230 : Forces 13 101 12 [1,3,11,10,8,6,9,0,5,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step204231 : Forces 13 101 12 [1,3,0,10,8,6,9,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204232 : Forces 13 101 12 [1,3,0,10,8,6,9,0,5,7,11,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step129425 : Forces 13 101 11 [1,3,0,10,8,6,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204231⟩, True.intro⟩, True.intro⟩, step204232⟩, True.intro⟩
  decide +kernel

theorem step129426 : Forces 13 101 11 [1,3,0,0,8,6,9,10,5,7,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step129427 : Forces 13 101 11 [1,3,0,0,8,6,9,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71332 : Forces 13 101 10 [1,3,0,0,8,6,9,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129424⟩, step129425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129426⟩, True.intro⟩, True.intro⟩, step129427⟩, True.intro⟩
  decide +kernel

theorem step71333 : Forces 13 101 10 [1,3,0,0,8,6,0,9,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step71334 : Forces 13 101 10 [1,3,0,0,8,6,0,0,5,7,9,2] [] Required := by
  refine priced 10000 [(769,p 0x5511ce60e728d24318818c2),(769,p 0x5511ce60e728d1c318818c2),(770,p 0x54f1ce60e728d1c318818c2),(769,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step33212 : Forces 13 101 9 [1,3,0,0,8,6,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71330⟩, step71331⟩, True.intro⟩, True.intro⟩, step71332⟩, step71333⟩, True.intro⟩, True.intro⟩, step71334⟩, True.intro⟩
  decide +kernel

theorem step71335 : Forces 13 101 10 [1,3,0,0,0,6,8,0,5,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step71336 : Forces 13 101 10 [1,3,9,0,0,6,8,0,5,7,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step71337 : Forces 13 101 10 [1,3,0,9,0,6,8,0,5,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step129428 : Forces 13 101 11 [1,3,0,0,9,6,8,0,5,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step129429 : Forces 13 101 11 [1,3,10,0,9,6,8,0,5,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step204233 : Forces 13 101 12 [1,3,0,10,9,6,8,0,5,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step204234 : Forces 13 101 12 [1,3,11,10,9,6,8,0,5,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step204235 : Forces 13 101 12 [1,3,0,10,9,6,8,11,5,7,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step204236 : Forces 13 101 12 [1,3,0,10,9,6,8,0,5,7,11,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step129430 : Forces 13 101 11 [1,3,0,10,9,6,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step204233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204235⟩, True.intro⟩, True.intro⟩, step204236⟩, True.intro⟩
  decide +kernel

theorem step129431 : Forces 13 101 11 [1,3,0,0,9,6,8,10,5,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129432 : Forces 13 101 11 [1,3,0,0,9,6,8,0,5,7,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step71338 : Forces 13 101 10 [1,3,0,0,9,6,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step129428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129429⟩, step129430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129431⟩, True.intro⟩, True.intro⟩, step129432⟩, True.intro⟩
  decide +kernel

theorem step71339 : Forces 13 101 10 [1,3,0,0,0,6,8,9,5,7,0,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step71340 : Forces 13 101 10 [1,3,0,0,0,6,8,0,5,7,9,2] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step33213 : Forces 13 101 9 [1,3,0,0,0,6,8,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step71335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71336⟩, step71337⟩, step71338⟩, True.intro⟩, True.intro⟩, step71339⟩, True.intro⟩, True.intro⟩, step71340⟩, True.intro⟩
  decide +kernel

theorem step33214 : Forces 13 101 9 [1,3,0,0,0,6,0,8,5,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step33215 : Forces 13 101 9 [1,3,0,0,0,6,0,0,5,7,8,2] [] Required := by
  refine priced 9 [(1,p 0xba641cc3cd24418820c2),(1,p 0x99e39cc34b1c318818c2),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step14665 : Forces 13 101 8 [1,3,0,0,0,6,0,0,5,7,0,2] [] Required := by
  refine splitGap ?_ step33209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33210⟩, step33211⟩, step33212⟩, True.intro⟩, step33213⟩, step33214⟩, True.intro⟩, True.intro⟩, step33215⟩, True.intro⟩
  decide +kernel

end Pure13L101
