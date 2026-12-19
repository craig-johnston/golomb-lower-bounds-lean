import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38506 : Forces 14 118 11 [1,6,0,0,9,4,8,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step38507 : Forces 14 118 11 [1,6,10,0,9,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db6d5290712830941478e41862083102),(1,p 0x1b55344841c2908),(4,p 0x2eaa64210)] ?_
  decide +kernel

theorem step38508 : Forces 14 118 11 [1,6,0,10,9,4,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step38509 : Forces 14 118 11 [1,6,0,0,9,4,8,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x6db6cc4a0524e29261492913c718838c2),(1714,p 0xdaea92940d1c318818c2),(571,p 0x5494a418c6)] ?_
  decide +kernel

theorem step73041 : Forces 14 118 12 [1,6,0,0,9,4,8,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step73042 : Forces 14 118 12 [1,6,11,0,9,4,8,0,10,0,0,3,2] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa495290712830941478c41862083102),(1538,p 0xdaa52924c841c2908),(257,p 0x36a94a4884202108),(1282,p 0x5294)] ?_
  decide +kernel

theorem step73043 : Forces 14 118 12 [1,6,0,11,9,4,8,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(342,p 0x36d9aa49b29071483094144a083c618830c2),(513,p 0x1b6cd524a928389418420a34518828c2),(427,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step73044 : Forces 14 118 12 [1,6,0,0,9,4,8,11,10,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step73045 : Forces 14 118 12 [1,6,0,0,9,4,8,0,10,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step73046 : Forces 14 118 12 [1,6,0,0,9,4,8,0,10,0,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x5ca524990838b1c318818c2),(1,p 0x529421081618c6)] ?_
  decide +kernel

theorem step38510 : Forces 14 118 11 [1,6,0,0,9,4,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step73041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73042⟩, step73043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73044⟩, True.intro⟩, step73045⟩, step73046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73047 : Forces 14 118 12 [1,6,0,0,9,4,8,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step73048 : Forces 14 118 12 [1,6,11,0,9,4,8,0,0,10,0,3,2] [] Required := by
  refine priced 10003 [(513,p 0x366ad46d5290714830941478e41862083102),(513,p 0x6cd5a8aa6420e21061a2106),(769,p 0x6ad64c84202108),(1538,p 0x264210)] ?_
  decide +kernel

theorem step73049 : Forces 14 118 12 [1,6,0,11,9,4,8,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step73050 : Forces 14 118 12 [1,6,0,0,9,4,8,11,0,10,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x366ad46cd4a0524e29261492913c618830c2),(113,p 0x366ad46cc4a0524e29261292913c618830c2),(735,p 0x6cc5a8a92940d24318818c2),(565,p 0xd5aca92940b1c318818c2),(226,p 0x18c6)] ?_
  decide +kernel

theorem step73051 : Forces 14 118 12 [1,6,0,0,9,4,8,0,11,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step73052 : Forces 14 118 12 [1,6,0,0,9,4,8,0,0,10,11,3,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step38511 : Forces 14 118 11 [1,6,0,0,9,4,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step73047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73048⟩, step73049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73050⟩, step73051⟩, True.intro⟩, step73052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38512 : Forces 14 118 11 [1,6,0,0,9,4,8,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20724 : Forces 14 118 10 [1,6,0,0,9,4,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38507⟩, step38508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38509⟩, step38510⟩, step38511⟩, step38512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20725 : Forces 14 118 10 [1,6,0,0,0,4,8,9,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step38513 : Forces 14 118 11 [1,6,0,0,0,4,8,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step73053 : Forces 14 118 12 [1,6,10,0,0,4,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step154114 : Forces 14 118 14 [1,6,10,11,0,4,8,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154115 : Forces 14 118 14 [1,6,10,11,13,4,8,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step154116 : Forces 14 118 14 [1,6,10,11,0,4,8,13,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170314 : Forces 14 118 15 [1,6,10,11,0,4,8,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170315 : Forces 14 118 15 [1,6,10,11,14,4,8,0,9,13,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step170316 : Forces 14 118 15 [1,6,10,11,0,4,8,14,9,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step170317 : Forces 14 118 15 [1,6,10,11,0,4,8,0,9,13,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154117 : Forces 14 118 14 [1,6,10,11,0,4,8,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170315⟩, True.intro⟩, True.intro⟩, step170316⟩, True.intro⟩, True.intro⟩, step170317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154118 : Forces 14 118 14 [1,6,10,11,0,4,8,0,9,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120116 : Forces 14 118 13 [1,6,10,11,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step154114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154115⟩, True.intro⟩, True.intro⟩, step154116⟩, True.intro⟩, step154117⟩, step154118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73054 : Forces 14 118 12 [1,6,10,11,0,4,8,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120116
  decide +kernel

theorem step73055 : Forces 14 118 12 [1,6,10,0,11,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step73056 : Forces 14 118 12 [1,6,10,0,0,4,8,11,9,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xdae529229481e68841842082102),(1,p 0x1b54a5247922106),(1,p 0x1b54a5246922106),(2,p 0x5294)] ?_
  decide +kernel

theorem step154119 : Forces 14 118 14 [1,6,10,0,0,4,8,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170318 : Forces 14 118 15 [1,6,10,13,0,4,8,0,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170319 : Forces 14 118 15 [1,6,10,13,14,4,8,0,9,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step170320 : Forces 14 118 15 [1,6,10,13,0,4,8,14,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step170321 : Forces 14 118 15 [1,6,10,13,0,4,8,0,9,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154120 : Forces 14 118 14 [1,6,10,13,0,4,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step170318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170319⟩, True.intro⟩, True.intro⟩, step170320⟩, True.intro⟩, True.intro⟩, step170321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154121 : Forces 14 118 14 [1,6,10,0,13,4,8,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step170322 : Forces 14 118 15 [1,6,10,0,0,4,8,13,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170323 : Forces 14 118 15 [1,6,10,14,0,4,8,13,9,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step178988 : Forces 14 118 16 [1,6,10,0,14,4,8,13,9,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178989 : Forces 14 118 16 [1,6,10,15,14,4,8,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step178990 : Forces 14 118 16 [1,6,10,0,14,4,8,13,9,11,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170324 : Forces 14 118 15 [1,6,10,0,14,4,8,13,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step178988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170325 : Forces 14 118 15 [1,6,10,0,0,4,8,13,9,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step154122 : Forces 14 118 14 [1,6,10,0,0,4,8,13,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step170322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170323⟩, step170324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154123 : Forces 14 118 14 [1,6,10,0,0,4,8,0,9,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step120117 : Forces 14 118 13 [1,6,10,0,0,4,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154120⟩, step154121⟩, True.intro⟩, True.intro⟩, step154122⟩, True.intro⟩, True.intro⟩, step154123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73057 : Forces 14 118 12 [1,6,10,0,0,4,8,0,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120117
  decide +kernel

theorem step73058 : Forces 14 118 12 [1,6,10,0,0,4,8,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38514 : Forces 14 118 11 [1,6,10,0,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73054⟩, step73055⟩, True.intro⟩, True.intro⟩, step73056⟩, True.intro⟩, step73057⟩, step73058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73059 : Forces 14 118 12 [1,6,0,10,0,4,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154124 : Forces 14 118 14 [1,6,11,10,0,4,8,0,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step154125 : Forces 14 118 14 [1,6,11,10,13,4,8,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step154126 : Forces 14 118 14 [1,6,11,10,0,4,8,13,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step170326 : Forces 14 118 15 [1,6,11,10,0,4,8,0,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170327 : Forces 14 118 15 [1,6,11,10,14,4,8,0,9,13,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step170328 : Forces 14 118 15 [1,6,11,10,0,4,8,14,9,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step170329 : Forces 14 118 15 [1,6,11,10,0,4,8,0,9,13,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step154127 : Forces 14 118 14 [1,6,11,10,0,4,8,0,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170327⟩, True.intro⟩, True.intro⟩, step170328⟩, True.intro⟩, True.intro⟩, step170329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154128 : Forces 14 118 14 [1,6,11,10,0,4,8,0,9,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120118 : Forces 14 118 13 [1,6,11,10,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step154124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154125⟩, True.intro⟩, True.intro⟩, step154126⟩, True.intro⟩, step154127⟩, step154128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73060 : Forces 14 118 12 [1,6,11,10,0,4,8,0,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120118
  decide +kernel

theorem step73061 : Forces 14 118 12 [1,6,0,10,11,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x36d9aa497290714830941442083c618830c2),(476,p 0x1b6cd524a928389418420a34418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step154129 : Forces 14 118 14 [1,6,0,10,0,4,8,11,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step154130 : Forces 14 118 14 [1,6,13,10,0,4,8,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step154131 : Forces 14 118 14 [1,6,0,10,13,4,8,11,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step170330 : Forces 14 118 15 [1,6,0,10,0,4,8,11,9,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170331 : Forces 14 118 15 [1,6,14,10,0,4,8,11,9,13,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step170332 : Forces 14 118 15 [1,6,0,10,14,4,8,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step170333 : Forces 14 118 15 [1,6,0,10,0,4,8,11,9,13,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step154132 : Forces 14 118 14 [1,6,0,10,0,4,8,11,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step170330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170331⟩, True.intro⟩, step170332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154133 : Forces 14 118 14 [1,6,0,10,0,4,8,11,9,0,13,3,2] [] Required := by
  refine priced 10002 [(833,p 0x365a92294822394824418820c2),(834,p 0x1b29491e314824418820c2)] ?_
  decide +kernel

theorem step120119 : Forces 14 118 13 [1,6,0,10,0,4,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step154129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154130⟩, True.intro⟩, step154131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154132⟩, step154133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73062 : Forces 14 118 12 [1,6,0,10,0,4,8,11,9,0,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120119
  decide +kernel

theorem step154134 : Forces 14 118 14 [1,6,0,10,0,4,8,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154135 : Forces 14 118 14 [1,6,13,10,0,4,8,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154136 : Forces 14 118 14 [1,6,0,10,13,4,8,0,9,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step170334 : Forces 14 118 15 [1,6,0,10,0,4,8,13,9,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step170335 : Forces 14 118 15 [1,6,14,10,0,4,8,13,9,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step170336 : Forces 14 118 15 [1,6,0,10,14,4,8,13,9,11,0,3,2] [] Required := by
  refine priced 100 [(1,p 0xd9ab50d5a462d034618830c2),(4,p 0xd9ab50d5a45ad034518828c2),(1,p 0x6cd5a86ad234518828c2),(1,p 0x6cd5a86ad22c418820c2),(1,p 0x6cd5a85ad22c418820c2),(3,p 0x366ad424418820c2),(1,p 0x366ad424318818c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step170337 : Forces 14 118 15 [1,6,0,10,0,4,8,13,9,11,14,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step154137 : Forces 14 118 14 [1,6,0,10,0,4,8,13,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step170334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170335⟩, True.intro⟩, step170336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154138 : Forces 14 118 14 [1,6,0,10,0,4,8,0,9,11,13,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step120120 : Forces 14 118 13 [1,6,0,10,0,4,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154135⟩, True.intro⟩, step154136⟩, True.intro⟩, True.intro⟩, step154137⟩, True.intro⟩, True.intro⟩, step154138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73063 : Forces 14 118 12 [1,6,0,10,0,4,8,0,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120120
  decide +kernel

theorem step154139 : Forces 14 118 14 [1,6,0,10,0,4,8,0,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154140 : Forces 14 118 14 [1,6,13,10,0,4,8,0,9,0,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x1b2949264a0e21061e3148)] ?_
  decide +kernel

theorem step154141 : Forces 14 118 14 [1,6,0,10,13,4,8,0,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step178991 : Forces 14 118 16 [1,6,0,10,0,4,8,13,9,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178992 : Forces 14 118 16 [1,6,15,10,0,4,8,13,9,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step178993 : Forces 14 118 16 [1,6,0,10,15,4,8,13,9,0,11,3,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step178994 : Forces 14 118 16 [1,6,0,10,0,4,8,13,9,15,11,3,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step170338 : Forces 14 118 15 [1,6,0,10,0,4,8,13,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step178991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178992⟩, True.intro⟩, step178993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154142 : Forces 14 118 14 [1,6,0,10,0,4,8,13,9,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step170338
  decide +kernel

theorem step154143 : Forces 14 118 14 [1,6,0,10,0,4,8,0,9,13,11,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step120121 : Forces 14 118 13 [1,6,0,10,0,4,8,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step154139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154140⟩, True.intro⟩, step154141⟩, True.intro⟩, True.intro⟩, step154142⟩, True.intro⟩, step154143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73064 : Forces 14 118 12 [1,6,0,10,0,4,8,0,9,0,11,3,2] [] Required := by
  refine advance 5 7 ?_ step120121
  decide +kernel

theorem step38515 : Forces 14 118 11 [1,6,0,10,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73060⟩, True.intro⟩, step73061⟩, True.intro⟩, True.intro⟩, step73062⟩, True.intro⟩, step73063⟩, step73064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73065 : Forces 14 118 12 [1,6,0,0,10,4,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step73066 : Forces 14 118 12 [1,6,11,0,10,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x36d9aa497290714830941478e41862083102),(1,p 0xdaa52924c841c2108),(1,p 0x36a94a4884202108)] ?_
  decide +kernel

theorem step73067 : Forces 14 118 12 [1,6,0,11,10,4,8,0,9,0,0,3,2] [] Required := by
  refine priced 9997 [(476,p 0x36d9aa497290714830941442083c618830c2),(476,p 0x1b6cd524a928389418420a34418820c2),(953,p 0x5ad6)] ?_
  decide +kernel

theorem step73068 : Forces 14 118 12 [1,6,0,0,10,4,8,11,9,0,0,3,2] [] Required := by
  refine priced 9997 [(282,p 0x36d9aa48d520528e294614a2913c618830c2),(113,p 0x1b6cd5246290294714a3113c618830c2),(735,p 0x36c94a48d24318818c2),(565,p 0x36a94a48b1c318818c2),(226,p 0xa52818c6)] ?_
  decide +kernel

theorem step154144 : Forces 14 118 14 [1,6,0,0,10,4,8,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154145 : Forces 14 118 14 [1,6,13,0,10,4,8,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step154146 : Forces 14 118 14 [1,6,0,13,10,4,8,0,9,11,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154147 : Forces 14 118 14 [1,6,0,0,10,4,8,13,9,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step154148 : Forces 14 118 14 [1,6,0,0,10,4,8,0,9,11,13,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x13210710830d24318818c2),(1428,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step120122 : Forces 14 118 13 [1,6,0,0,10,4,8,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step154144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154145⟩, step154146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154147⟩, True.intro⟩, True.intro⟩, step154148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73069 : Forces 14 118 12 [1,6,0,0,10,4,8,0,9,11,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120122
  decide +kernel

theorem step73070 : Forces 14 118 12 [1,6,0,0,10,4,8,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38516 : Forces 14 118 11 [1,6,0,0,10,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step73065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73066⟩, step73067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step73068⟩, True.intro⟩, step73069⟩, step73070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38517 : Forces 14 118 11 [1,6,0,0,0,4,8,10,9,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529044d24418820c2)] ?_
  decide +kernel

theorem step73071 : Forces 14 118 12 [1,6,0,0,0,4,8,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step154149 : Forces 14 118 14 [1,6,11,0,0,4,8,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step170339 : Forces 14 118 15 [1,6,11,13,0,4,8,0,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step170340 : Forces 14 118 15 [1,6,11,13,14,4,8,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step170341 : Forces 14 118 15 [1,6,11,13,0,4,8,14,9,10,0,3,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step170342 : Forces 14 118 15 [1,6,11,13,0,4,8,0,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154150 : Forces 14 118 14 [1,6,11,13,0,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step170339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170340⟩, True.intro⟩, True.intro⟩, step170341⟩, True.intro⟩, True.intro⟩, step170342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154151 : Forces 14 118 14 [1,6,11,0,13,4,8,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step170343 : Forces 14 118 15 [1,6,11,0,0,4,8,13,9,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step170344 : Forces 14 118 15 [1,6,11,14,0,4,8,13,9,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step170345 : Forces 14 118 15 [1,6,11,0,14,4,8,13,9,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step170346 : Forces 14 118 15 [1,6,11,0,0,4,8,13,9,10,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step154152 : Forces 14 118 14 [1,6,11,0,0,4,8,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step170343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170344⟩, step170345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154153 : Forces 14 118 14 [1,6,11,0,0,4,8,0,9,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step120123 : Forces 14 118 13 [1,6,11,0,0,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step154150⟩, step154151⟩, True.intro⟩, True.intro⟩, step154152⟩, True.intro⟩, True.intro⟩, step154153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73072 : Forces 14 118 12 [1,6,11,0,0,4,8,0,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120123
  decide +kernel

theorem step154154 : Forces 14 118 14 [1,6,0,11,0,4,8,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step154155 : Forces 14 118 14 [1,6,13,11,0,4,8,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154156 : Forces 14 118 14 [1,6,0,11,13,4,8,0,9,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154157 : Forces 14 118 14 [1,6,0,11,0,4,8,13,9,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad4356922394834418820c2)] ?_
  decide +kernel

theorem step154158 : Forces 14 118 14 [1,6,0,11,0,4,8,0,9,10,13,3,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step120124 : Forces 14 118 13 [1,6,0,11,0,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154155⟩, True.intro⟩, step154156⟩, True.intro⟩, True.intro⟩, step154157⟩, True.intro⟩, True.intro⟩, step154158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73073 : Forces 14 118 12 [1,6,0,11,0,4,8,0,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120124
  decide +kernel

theorem step154159 : Forces 14 118 14 [1,6,0,0,11,4,8,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step154160 : Forces 14 118 14 [1,6,13,0,11,4,8,0,9,10,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step154161 : Forces 14 118 14 [1,6,0,13,11,4,8,0,9,10,0,3,2] [] Required := by
  refine priced 10002 [(156,p 0x1b356a1ab497290714830941442083c618830c2),(469,p 0xd9ab50d5a4a948389418420a34518828c2),(469,p 0xd9ab50d5a4a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step154162 : Forces 14 118 14 [1,6,0,0,11,4,8,13,9,10,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x366ad4356916b40f34518828c2),(217,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step154163 : Forces 14 118 14 [1,6,0,0,11,4,8,0,9,10,13,3,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step120125 : Forces 14 118 13 [1,6,0,0,11,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step154159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154160⟩, step154161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154162⟩, True.intro⟩, True.intro⟩, step154163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73074 : Forces 14 118 12 [1,6,0,0,11,4,8,0,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step120125
  decide +kernel

theorem step73075 : Forces 14 118 12 [1,6,0,0,0,4,8,11,9,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step73076 : Forces 14 118 12 [1,6,0,0,0,4,8,0,9,10,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step38518 : Forces 14 118 11 [1,6,0,0,0,4,8,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step73071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step73072⟩, step73073⟩, step73074⟩, True.intro⟩, True.intro⟩, step73075⟩, True.intro⟩, True.intro⟩, step73076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38519 : Forces 14 118 11 [1,6,0,0,0,4,8,0,9,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x365a924c941c4a0c3cd24418820c2),(1428,p 0x14a50842069218c6)] ?_
  decide +kernel

theorem step20726 : Forces 14 118 10 [1,6,0,0,0,4,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step38513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38514⟩, step38515⟩, step38516⟩, True.intro⟩, True.intro⟩, step38517⟩, True.intro⟩, step38518⟩, step38519⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
