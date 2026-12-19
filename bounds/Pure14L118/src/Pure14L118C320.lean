import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29893 : Forces 14 118 11 [1,3,0,0,0,6,8,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step29894 : Forces 14 118 11 [1,3,10,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step55210 : Forces 14 118 12 [1,3,0,10,0,6,8,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55211 : Forces 14 118 12 [1,3,11,10,0,6,8,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step55212 : Forces 14 118 12 [1,3,0,10,11,6,8,0,5,0,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290714830941442083c618830c2),(769,p 0x2e5294),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step55213 : Forces 14 118 12 [1,3,0,10,0,6,8,11,5,0,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e294626494834618830c2),(278,p 0xdb25a9229481e314824418820c2),(833,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step95289 : Forces 14 118 13 [1,3,0,10,0,6,8,0,5,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95290 : Forces 14 118 13 [1,3,12,10,0,6,8,0,5,11,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step95291 : Forces 14 118 13 [1,3,0,10,12,6,8,0,5,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step95292 : Forces 14 118 13 [1,3,0,10,0,6,8,12,5,11,0,7,2] [] Required := by
  refine priced 9996 [(370,p 0xd9ab50d5a46ad02d6726414834618830c2),(741,p 0x1b356a1e314824418820c2),(185,p 0x1b2d6a1a314824418820c2)] ?_
  decide +kernel

theorem step95293 : Forces 14 118 13 [1,3,0,10,0,6,8,0,5,11,12,7,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55214 : Forces 14 118 12 [1,3,0,10,0,6,8,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step95289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95290⟩, True.intro⟩, step95291⟩, True.intro⟩, True.intro⟩, step95292⟩, True.intro⟩, True.intro⟩, step95293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95294 : Forces 14 118 13 [1,3,0,10,0,6,8,0,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step137476 : Forces 14 118 14 [1,3,12,10,0,6,8,0,5,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step137477 : Forces 14 118 14 [1,3,12,10,13,6,8,0,5,0,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step137478 : Forces 14 118 14 [1,3,12,10,0,6,8,13,5,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step137479 : Forces 14 118 14 [1,3,12,10,0,6,8,0,5,13,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step95295 : Forces 14 118 13 [1,3,12,10,0,6,8,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step137476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137477⟩, True.intro⟩, True.intro⟩, step137478⟩, True.intro⟩, step137479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95296 : Forces 14 118 13 [1,3,0,10,12,6,8,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step95297 : Forces 14 118 13 [1,3,0,10,0,6,8,12,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step95298 : Forces 14 118 13 [1,3,0,10,0,6,8,0,5,12,11,7,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55215 : Forces 14 118 12 [1,3,0,10,0,6,8,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95295⟩, True.intro⟩, step95296⟩, True.intro⟩, True.intro⟩, step95297⟩, True.intro⟩, step95298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29895 : Forces 14 118 11 [1,3,0,10,0,6,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55211⟩, True.intro⟩, step55212⟩, True.intro⟩, True.intro⟩, step55213⟩, True.intro⟩, step55214⟩, step55215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55216 : Forces 14 118 12 [1,3,0,0,10,6,8,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step55217 : Forces 14 118 12 [1,3,11,0,10,6,8,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step55218 : Forces 14 118 12 [1,3,0,11,10,6,8,0,5,0,0,7,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa497290714830941442083c618830c2),(769,p 0x2e5294),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step55219 : Forces 14 118 12 [1,3,0,0,10,6,8,11,5,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55220 : Forces 14 118 12 [1,3,0,0,10,6,8,0,5,11,0,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step95299 : Forces 14 118 13 [1,3,0,0,10,6,8,0,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95300 : Forces 14 118 13 [1,3,12,0,10,6,8,0,5,0,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step95301 : Forces 14 118 13 [1,3,0,12,10,6,8,0,5,0,11,7,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd524b9483894184a0a34618830c2),(454,p 0x6cd524b9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step95302 : Forces 14 118 13 [1,3,0,0,10,6,8,12,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step95303 : Forces 14 118 13 [1,3,0,0,10,6,8,0,5,12,11,7,2] [] Required := by
  refine priced 9999 [(870,p 0x15250712830f2c418820c2),(434,p 0x15250712830d24418820c2),(435,p 0x1284091c318818c2)] ?_
  decide +kernel

theorem step55221 : Forces 14 118 12 [1,3,0,0,10,6,8,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95300⟩, step95301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95302⟩, True.intro⟩, step95303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29896 : Forces 14 118 11 [1,3,0,0,10,6,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55217⟩, step55218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55219⟩, True.intro⟩, step55220⟩, step55221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29897 : Forces 14 118 11 [1,3,0,0,0,6,8,10,5,0,0,7,2] [] Required := by
  refine priced 9997 [(256,p 0x6db35491aa40d51c5a8c5533c718838c2),(342,p 0x1b6cb52452903cd24418820c2),(428,p 0x1b5ca52452903cd24418820c2),(512,p 0xdaa52923491c318818c2),(257,p 0xb5ac2108)] ?_
  decide +kernel

theorem step55222 : Forces 14 118 12 [1,3,0,0,0,6,8,0,5,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step55223 : Forces 14 118 12 [1,3,11,0,0,6,8,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55224 : Forces 14 118 12 [1,3,0,11,0,6,8,0,5,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step95304 : Forces 14 118 13 [1,3,0,0,11,6,8,0,5,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step95305 : Forces 14 118 13 [1,3,12,0,11,6,8,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step95306 : Forces 14 118 13 [1,3,0,12,11,6,8,0,5,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step95307 : Forces 14 118 13 [1,3,0,0,11,6,8,12,5,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step95308 : Forces 14 118 13 [1,3,0,0,11,6,8,0,5,10,12,7,2] [] Required := by
  refine priced 9999 [(870,p 0x15250712830f2c418820c2),(434,p 0x15250712830d24418820c2),(435,p 0x1284091c318818c2)] ?_
  decide +kernel

theorem step55225 : Forces 14 118 12 [1,3,0,0,11,6,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step95304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95305⟩, step95306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95307⟩, True.intro⟩, True.intro⟩, step95308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55226 : Forces 14 118 12 [1,3,0,0,0,6,8,11,5,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step55227 : Forces 14 118 12 [1,3,0,0,0,6,8,0,5,10,11,7,2] [] Required := by
  refine priced 10002 [(113,p 0x6ca41c520c54f34618830c2),(440,p 0x5ca41c4a0c44f34518828c2),(11,p 0x54941c420c44d24418820c2),(599,p 0x54941c420c3cd24418820c2),(11,p 0x54841c420c3cb24318818c2),(180,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step29898 : Forces 14 118 11 [1,3,0,0,0,6,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step55222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55223⟩, step55224⟩, step55225⟩, True.intro⟩, True.intro⟩, step55226⟩, True.intro⟩, True.intro⟩, step55227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55228 : Forces 14 118 12 [1,3,0,0,0,6,8,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55229 : Forces 14 118 12 [1,3,11,0,0,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step95309 : Forces 14 118 13 [1,3,0,11,0,6,8,0,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step137480 : Forces 14 118 14 [1,3,12,11,0,6,8,0,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step137481 : Forces 14 118 14 [1,3,12,11,13,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step137482 : Forces 14 118 14 [1,3,12,11,0,6,8,13,5,0,10,7,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step137483 : Forces 14 118 14 [1,3,12,11,0,6,8,0,5,13,10,7,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step95310 : Forces 14 118 13 [1,3,12,11,0,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137481⟩, True.intro⟩, True.intro⟩, step137482⟩, True.intro⟩, step137483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137484 : Forces 14 118 14 [1,3,0,11,12,6,8,0,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137485 : Forces 14 118 14 [1,3,13,11,12,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137486 : Forces 14 118 14 [1,3,0,11,12,6,8,13,5,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step137487 : Forces 14 118 14 [1,3,0,11,12,6,8,0,5,13,10,7,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step95311 : Forces 14 118 13 [1,3,0,11,12,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137486⟩, True.intro⟩, step137487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95312 : Forces 14 118 13 [1,3,0,11,0,6,8,12,5,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step95313 : Forces 14 118 13 [1,3,0,11,0,6,8,0,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55230 : Forces 14 118 12 [1,3,0,11,0,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95310⟩, True.intro⟩, step95311⟩, True.intro⟩, True.intro⟩, step95312⟩, True.intro⟩, step95313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55231 : Forces 14 118 12 [1,3,0,0,11,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step55232 : Forces 14 118 12 [1,3,0,0,0,6,8,11,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step55233 : Forces 14 118 12 [1,3,0,0,0,6,8,0,5,11,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step29899 : Forces 14 118 11 [1,3,0,0,0,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55229⟩, step55230⟩, step55231⟩, True.intro⟩, True.intro⟩, step55232⟩, True.intro⟩, step55233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16122 : Forces 14 118 10 [1,3,0,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29894⟩, step29895⟩, step29896⟩, True.intro⟩, True.intro⟩, step29897⟩, True.intro⟩, step29898⟩, step29899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7821 : Forces 14 118 9 [1,3,0,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16122
  decide +kernel

theorem step29900 : Forces 14 118 11 [1,3,0,0,0,6,0,8,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29901 : Forces 14 118 11 [1,3,10,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step55234 : Forces 14 118 12 [1,3,0,10,0,6,0,8,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step55235 : Forces 14 118 12 [1,3,11,10,0,6,0,8,5,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a3148),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step55236 : Forces 14 118 12 [1,3,0,10,11,6,0,8,5,0,0,7,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step55237 : Forces 14 118 12 [1,3,0,10,0,6,11,8,5,0,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e294626494834618830c2),(278,p 0xdb25a9229481e314824418820c2),(833,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step55238 : Forces 14 118 12 [1,3,0,10,0,6,0,8,5,11,0,7,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad435691ab41528e626414834618830c2),(139,p 0x366ad435691ab41528e622394834618830c2),(277,p 0x1b356a16b49324e61a314824418820c2),(278,p 0xd98b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step95314 : Forces 14 118 13 [1,3,0,10,0,6,0,8,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step163530 : Forces 14 118 15 [1,3,12,10,0,6,0,8,5,0,11,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step163531 : Forces 14 118 15 [1,3,12,10,14,6,0,8,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step163532 : Forces 14 118 15 [1,3,12,10,0,6,14,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step163533 : Forces 14 118 15 [1,3,12,10,0,6,0,8,5,14,11,7,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step137488 : Forces 14 118 14 [1,3,12,10,0,6,0,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step163530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163531⟩, True.intro⟩, step163532⟩, True.intro⟩, True.intro⟩, step163533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95315 : Forces 14 118 13 [1,3,12,10,0,6,0,8,5,0,11,7,2] [] Required := by
  refine advance 7 9 ?_ step137488
  decide +kernel

theorem step95316 : Forces 14 118 13 [1,3,0,10,12,6,0,8,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step95317 : Forces 14 118 13 [1,3,0,10,0,6,12,8,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step95318 : Forces 14 118 13 [1,3,0,10,0,6,0,8,5,12,11,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step55239 : Forces 14 118 12 [1,3,0,10,0,6,0,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95315⟩, True.intro⟩, step95316⟩, True.intro⟩, step95317⟩, True.intro⟩, True.intro⟩, step95318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29902 : Forces 14 118 11 [1,3,0,10,0,6,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55235⟩, True.intro⟩, step55236⟩, True.intro⟩, step55237⟩, True.intro⟩, True.intro⟩, step55238⟩, step55239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29903 : Forces 14 118 11 [1,3,0,0,10,6,0,8,5,0,0,7,2] [] Required := by
  refine priced 10004 [(145,p 0x6db35491aa41528e612729134618830c2),(290,p 0x6db35491aa41528e612728f34618830c2),(145,p 0x6db354918a41528e612728f34618830c2),(145,p 0x6db354916a41524e612728f34618830c2),(434,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step29904 : Forces 14 118 11 [1,3,0,0,0,6,10,8,5,0,0,7,2] [] Required := by
  refine priced 9997 [(256,p 0x6db35491aa40d51c5a8c5533c718838c2),(342,p 0x1b6cb52452903cd24418820c2),(428,p 0x1b5ca52452903cd24418820c2),(512,p 0xdaa52923491c318818c2),(257,p 0xb5ac2108)] ?_
  decide +kernel

theorem step29905 : Forces 14 118 11 [1,3,0,0,0,6,0,8,5,10,0,7,2] [] Required := by
  refine priced 10003 [(430,p 0x6cd5a86ad235682e51cc4cf34618830c2),(323,p 0x6cd5a86ad231682a51cc44d34518828c2),(215,p 0x1b2d6a2641cc34b24418820c2),(107,p 0x39ce2c91c318818c2)] ?_
  decide +kernel

theorem step55240 : Forces 14 118 12 [1,3,0,0,0,6,0,8,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step55241 : Forces 14 118 12 [1,3,11,0,0,6,0,8,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step95319 : Forces 14 118 13 [1,3,0,11,0,6,0,8,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step163534 : Forces 14 118 15 [1,3,12,11,0,6,0,8,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step163535 : Forces 14 118 15 [1,3,12,11,14,6,0,8,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step163536 : Forces 14 118 15 [1,3,12,11,0,6,14,8,5,0,10,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step163537 : Forces 14 118 15 [1,3,12,11,0,6,0,8,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137489 : Forces 14 118 14 [1,3,12,11,0,6,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163535⟩, True.intro⟩, step163536⟩, True.intro⟩, True.intro⟩, step163537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95320 : Forces 14 118 13 [1,3,12,11,0,6,0,8,5,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step137489
  decide +kernel

theorem step95321 : Forces 14 118 13 [1,3,0,11,12,6,0,8,5,0,10,7,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163538 : Forces 14 118 15 [1,3,0,11,0,6,12,8,5,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163539 : Forces 14 118 15 [1,3,14,11,0,6,12,8,5,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163540 : Forces 14 118 15 [1,3,0,11,14,6,12,8,5,0,10,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163541 : Forces 14 118 15 [1,3,0,11,0,6,12,8,5,14,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137490 : Forces 14 118 14 [1,3,0,11,0,6,12,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step163538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163539⟩, True.intro⟩, step163540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95322 : Forces 14 118 13 [1,3,0,11,0,6,12,8,5,0,10,7,2] [] Required := by
  refine advance 7 9 ?_ step137490
  decide +kernel

theorem step95323 : Forces 14 118 13 [1,3,0,11,0,6,0,8,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55242 : Forces 14 118 12 [1,3,0,11,0,6,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95320⟩, True.intro⟩, step95321⟩, True.intro⟩, step95322⟩, True.intro⟩, True.intro⟩, step95323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55243 : Forces 14 118 12 [1,3,0,0,11,6,0,8,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step55244 : Forces 14 118 12 [1,3,0,0,0,6,11,8,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step55245 : Forces 14 118 12 [1,3,0,0,0,6,0,8,5,11,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step29906 : Forces 14 118 11 [1,3,0,0,0,6,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55241⟩, step55242⟩, step55243⟩, True.intro⟩, step55244⟩, True.intro⟩, True.intro⟩, step55245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16123 : Forces 14 118 10 [1,3,0,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29901⟩, step29902⟩, step29903⟩, True.intro⟩, step29904⟩, True.intro⟩, True.intro⟩, step29905⟩, step29906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7822 : Forces 14 118 9 [1,3,0,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16123
  decide +kernel

theorem step7823 : Forces 14 118 9 [1,3,0,0,0,6,0,0,5,8,0,7,2] [] Required := by
  refine priced 10003 [(78,p 0xd9ab50d5a4daa51cc4cf34618830c2),(313,p 0xd9ab50d5a4baa51cc4cf34618830c2),(78,p 0xd9ab50d5a4baa51cc44f34618830c2),(390,p 0xd9ab50d5a4aaa49cc3cd2c418820c2),(157,p 0xd9ab50d5a4aa641cc3cd24418820c2),(156,p 0xb5ac89e39cc3491c318818c2),(78,p 0x2d6b2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step29907 : Forces 14 118 11 [1,3,0,0,0,6,0,0,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step29908 : Forces 14 118 11 [1,3,10,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x2e52924d11ce61a58841842082102),(2857,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step55246 : Forces 14 118 12 [1,3,0,10,0,6,0,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55247 : Forces 14 118 12 [1,3,11,10,0,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step55248 : Forces 14 118 12 [1,3,0,10,11,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step55249 : Forces 14 118 12 [1,3,0,10,0,6,11,0,5,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step95324 : Forces 14 118 13 [1,3,0,10,0,6,0,11,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95325 : Forces 14 118 13 [1,3,12,10,0,6,0,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137491 : Forces 14 118 14 [1,3,0,10,12,6,0,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step137492 : Forces 14 118 14 [1,3,13,10,12,6,0,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163542 : Forces 14 118 15 [1,3,0,10,12,6,13,11,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163543 : Forces 14 118 15 [1,3,14,10,12,6,13,11,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163544 : Forces 14 118 15 [1,3,0,10,12,6,13,11,5,14,8,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step137493 : Forces 14 118 14 [1,3,0,10,12,6,13,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137494 : Forces 14 118 14 [1,3,0,10,12,6,0,11,5,13,8,7,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step95326 : Forces 14 118 13 [1,3,0,10,12,6,0,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137493⟩, True.intro⟩, True.intro⟩, step137494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137495 : Forces 14 118 14 [1,3,0,10,0,6,12,11,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137496 : Forces 14 118 14 [1,3,13,10,0,6,12,11,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137497 : Forces 14 118 14 [1,3,0,10,13,6,12,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step137498 : Forces 14 118 14 [1,3,0,10,0,6,12,11,5,13,8,7,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step95327 : Forces 14 118 13 [1,3,0,10,0,6,12,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137496⟩, True.intro⟩, step137497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95328 : Forces 14 118 13 [1,3,0,10,0,6,0,11,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55250 : Forces 14 118 12 [1,3,0,10,0,6,0,11,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95325⟩, True.intro⟩, step95326⟩, True.intro⟩, step95327⟩, True.intro⟩, True.intro⟩, step95328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55251 : Forces 14 118 12 [1,3,0,10,0,6,0,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step29909 : Forces 14 118 11 [1,3,0,10,0,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55247⟩, True.intro⟩, step55248⟩, True.intro⟩, step55249⟩, step55250⟩, True.intro⟩, step55251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55252 : Forces 14 118 12 [1,3,0,0,10,6,0,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step55253 : Forces 14 118 12 [1,3,11,0,10,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step95329 : Forces 14 118 13 [1,3,0,11,10,6,0,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step95330 : Forces 14 118 13 [1,3,12,11,10,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137499 : Forces 14 118 14 [1,3,0,11,10,6,12,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137500 : Forces 14 118 14 [1,3,13,11,10,6,12,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137501 : Forces 14 118 14 [1,3,0,11,10,6,12,13,5,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step137502 : Forces 14 118 14 [1,3,0,11,10,6,12,0,5,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step95331 : Forces 14 118 13 [1,3,0,11,10,6,12,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137501⟩, True.intro⟩, step137502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95332 : Forces 14 118 13 [1,3,0,11,10,6,0,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95333 : Forces 14 118 13 [1,3,0,11,10,6,0,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55254 : Forces 14 118 12 [1,3,0,11,10,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95331⟩, step95332⟩, True.intro⟩, step95333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55255 : Forces 14 118 12 [1,3,0,0,10,6,11,0,5,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step55256 : Forces 14 118 12 [1,3,0,0,10,6,0,11,5,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step55257 : Forces 14 118 12 [1,3,0,0,10,6,0,0,5,11,8,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step29910 : Forces 14 118 11 [1,3,0,0,10,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55253⟩, step55254⟩, True.intro⟩, True.intro⟩, step55255⟩, step55256⟩, True.intro⟩, step55257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55258 : Forces 14 118 12 [1,3,0,0,0,6,10,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55259 : Forces 14 118 12 [1,3,11,0,0,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step95334 : Forces 14 118 13 [1,3,0,11,0,6,10,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95335 : Forces 14 118 13 [1,3,12,11,0,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137503 : Forces 14 118 14 [1,3,0,11,12,6,10,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137504 : Forces 14 118 14 [1,3,13,11,12,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137505 : Forces 14 118 14 [1,3,0,11,12,6,10,13,5,0,8,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step137506 : Forces 14 118 14 [1,3,0,11,12,6,10,0,5,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step95336 : Forces 14 118 13 [1,3,0,11,12,6,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137505⟩, True.intro⟩, step137506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95337 : Forces 14 118 13 [1,3,0,11,0,6,10,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95338 : Forces 14 118 13 [1,3,0,11,0,6,10,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55260 : Forces 14 118 12 [1,3,0,11,0,6,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95335⟩, True.intro⟩, step95336⟩, True.intro⟩, True.intro⟩, step95337⟩, True.intro⟩, step95338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55261 : Forces 14 118 12 [1,3,0,0,11,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step55262 : Forces 14 118 12 [1,3,0,0,0,6,10,11,5,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step55263 : Forces 14 118 12 [1,3,0,0,0,6,10,0,5,11,8,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step29911 : Forces 14 118 11 [1,3,0,0,0,6,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55259⟩, step55260⟩, step55261⟩, True.intro⟩, True.intro⟩, step55262⟩, True.intro⟩, step55263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29912 : Forces 14 118 11 [1,3,0,0,0,6,0,10,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29913 : Forces 14 118 11 [1,3,0,0,0,6,0,0,5,10,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16124 : Forces 14 118 10 [1,3,0,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step29907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29908⟩, step29909⟩, step29910⟩, True.intro⟩, step29911⟩, step29912⟩, True.intro⟩, step29913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7824 : Forces 14 118 9 [1,3,0,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step16124
  decide +kernel

theorem step3318 : Forces 14 118 8 [1,3,0,0,0,0,6,0,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524b94839344f34518828c2),(2,p 0x6db6ca524a9283913cd24418820c2),(2,p 0x1b6ca528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7825 : Forces 14 118 9 [1,3,7,0,0,0,6,0,5,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925ca41c9a278c41852082902),(2,p 0x36db6529254941c89e68841842082102),(2,p 0xdb652944c841c79a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7826 : Forces 14 118 9 [1,3,7,8,0,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 9998 [(771,p 0x1b6db35492e520e4d11ca40c51852882942),(143,p 0x36db2629254941c99e3148),(57,p 0x36daa52924c941c79a2948),(39,p 0xdb6a94a49321071e314a),(228,p 0x36d94a51321071e314a),(57,p 0x36d94a51321071e294a),(38,p 0xdb6529425081e294a),(5,p 0xd9ab589420398c),(5,p 0x6cd5ac318c),(109,p 0xc630318c)] ?_
  decide +kernel

theorem step7827 : Forces 14 118 9 [1,3,7,0,8,0,6,0,5,0,0,0,2] [] Required := by
  refine priced 9998 [(217,p 0x1b6db35492e520e4c931478c41852082902),(435,p 0x1b6db35492a520e4c831478a41852082902),(218,p 0x1b6d72d49264a0e3c731458841842082102),(434,p 0x1b6d72949264a0e3c731458841842082102),(1087,p 0x36b94a508420318c)] ?_
  decide +kernel

theorem step7828 : Forces 14 118 9 [1,3,7,0,0,8,6,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x1b6db35492e520e29062678c41862083102),(1111,p 0x1b6d72d49264a0e21061e58841842082102),(555,p 0x36baa52922108162108),(278,p 0xdae52942108162108),(278,p 0x36b94a508420294a),(556,p 0x1b5ca528294a)] ?_
  decide +kernel

theorem step7829 : Forces 14 118 9 [1,3,7,0,0,0,6,8,5,0,0,0,2] [] Required := by
  refine priced 10001 [(98,p 0x1b6db354916a40b51caa678a41852082902),(392,p 0x1b6db314916a40a51caa668a41852082902),(392,p 0x6db5ca52489a58841842082102),(294,p 0x6db5ca52489658841842082102),(197,p 0x6db5ca52479658841842082102),(392,p 0x6db54a5247962108),(294,p 0x6d754a5247962108),(392,p 0x1b5ca5287962108)] ?_
  decide +kernel

theorem step7830 : Forces 14 118 9 [1,3,7,0,0,0,6,0,5,8,0,0,2] [] Required := by
  refine priced 10001 [(426,p 0x1b6cd5a86ad25ca41caa278c41852082902),(212,p 0x1b6cd5a86ad25ca41c9a278c41852082902),(213,p 0x1b6cd5a86ad254a41c9a268a41852082902),(213,p 0x1b6cd5a85ad254941c89e58841842082102),(213,p 0x1b2d6b1e294a),(744,p 0x6b18)] ?_
  decide +kernel

theorem step7831 : Forces 14 118 9 [1,3,7,0,0,0,6,0,5,0,8,0,2] [] Required := by
  refine priced 10002 [(116,p 0x1b358b366a925ca41c9a678e41862083102),(175,p 0x1b358b366a925ca41c9a268a41852082902),(1221,p 0x1b358b2e5a924c941c79e58841842082102),(610,p 0x1b358b2e52924c841c79a2108),(87,p 0x6cd62c52944c841c79a2108)] ?_
  decide +kernel

theorem step7832 : Forces 14 118 9 [1,3,7,0,0,0,6,0,5,0,0,8,2] [] Required := by
  refine collision 1 3 11 13 10 ?_
  decide +kernel

theorem step3319 : Forces 14 118 8 [1,3,7,0,0,0,6,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7826⟩, step7827⟩, step7828⟩, True.intro⟩, step7829⟩, True.intro⟩, step7830⟩, step7831⟩, step7832⟩, True.intro⟩
  decide +kernel

end Pure14L118
