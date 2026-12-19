import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33184 : Forces 14 118 11 [1,3,0,0,9,0,8,0,0,6,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step63456 : Forces 14 118 12 [1,3,10,0,9,0,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step63457 : Forces 14 118 12 [1,3,10,11,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step110275 : Forces 14 118 13 [1,3,10,0,9,11,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step110276 : Forces 14 118 13 [1,3,10,12,9,11,8,0,0,6,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step110277 : Forces 14 118 13 [1,3,10,0,9,11,8,12,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step177298 : Forces 14 118 16 [1,3,10,0,9,11,8,0,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177299 : Forces 14 118 16 [1,3,10,15,9,11,8,0,12,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step183051 : Forces 14 118 17 [1,3,10,0,9,11,8,15,12,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183052 : Forces 14 118 17 [1,3,10,16,9,11,8,15,12,6,0,5,2] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step183053 : Forces 14 118 17 [1,3,10,0,9,11,8,15,12,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177300 : Forces 14 118 16 [1,3,10,0,9,11,8,15,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step183051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177301 : Forces 14 118 16 [1,3,10,0,9,11,8,0,12,6,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step167527 : Forces 14 118 15 [1,3,10,0,9,11,8,0,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177300⟩, True.intro⟩, True.intro⟩, step177301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149080 : Forces 14 118 14 [1,3,10,0,9,11,8,0,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167527
  decide +kernel

theorem step110278 : Forces 14 118 13 [1,3,10,0,9,11,8,0,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149080
  decide +kernel

theorem step110279 : Forces 14 118 13 [1,3,10,0,9,11,8,0,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63458 : Forces 14 118 12 [1,3,10,0,9,11,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110277⟩, step110278⟩, True.intro⟩, step110279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110280 : Forces 14 118 13 [1,3,10,0,9,0,8,11,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110281 : Forces 14 118 13 [1,3,10,12,9,0,8,11,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step177302 : Forces 14 118 16 [1,3,10,0,9,12,8,11,0,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step177303 : Forces 14 118 16 [1,3,10,15,9,12,8,11,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step177304 : Forces 14 118 16 [1,3,10,0,9,12,8,11,15,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step177305 : Forces 14 118 16 [1,3,10,0,9,12,8,11,0,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167528 : Forces 14 118 15 [1,3,10,0,9,12,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step177302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177304⟩, True.intro⟩, step177305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149081 : Forces 14 118 14 [1,3,10,0,9,12,8,11,0,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167528
  decide +kernel

theorem step110282 : Forces 14 118 13 [1,3,10,0,9,12,8,11,0,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149081
  decide +kernel

theorem step177306 : Forces 14 118 16 [1,3,10,0,9,0,8,11,12,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177307 : Forces 14 118 16 [1,3,10,15,9,0,8,11,12,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step177308 : Forces 14 118 16 [1,3,10,0,9,15,8,11,12,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step177309 : Forces 14 118 16 [1,3,10,0,9,0,8,11,12,6,15,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902)] ?_
  decide +kernel

theorem step167529 : Forces 14 118 15 [1,3,10,0,9,0,8,11,12,6,0,5,2] [] Required := by
  refine splitGap ?_ step177306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177307⟩, True.intro⟩, step177308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149082 : Forces 14 118 14 [1,3,10,0,9,0,8,11,12,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167529
  decide +kernel

theorem step110283 : Forces 14 118 13 [1,3,10,0,9,0,8,11,12,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149082
  decide +kernel

theorem step110284 : Forces 14 118 13 [1,3,10,0,9,0,8,11,0,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63459 : Forces 14 118 12 [1,3,10,0,9,0,8,11,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110281⟩, True.intro⟩, step110282⟩, True.intro⟩, True.intro⟩, step110283⟩, True.intro⟩, step110284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110285 : Forces 14 118 13 [1,3,10,0,9,0,8,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step110286 : Forces 14 118 13 [1,3,10,12,9,0,8,0,11,6,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step177310 : Forces 14 118 16 [1,3,10,0,9,12,8,0,11,6,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step177311 : Forces 14 118 16 [1,3,10,15,9,12,8,0,11,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step183054 : Forces 14 118 17 [1,3,10,0,9,12,8,15,11,6,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183055 : Forces 14 118 17 [1,3,10,16,9,12,8,15,11,6,0,5,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step183056 : Forces 14 118 17 [1,3,10,0,9,12,8,15,11,6,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step177312 : Forces 14 118 16 [1,3,10,0,9,12,8,15,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step183054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177313 : Forces 14 118 16 [1,3,10,0,9,12,8,0,11,6,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step167530 : Forces 14 118 15 [1,3,10,0,9,12,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step177310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177312⟩, True.intro⟩, True.intro⟩, step177313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149083 : Forces 14 118 14 [1,3,10,0,9,12,8,0,11,6,0,5,2] [] Required := by
  refine advance 0 3 ?_ step167530
  decide +kernel

theorem step110287 : Forces 14 118 13 [1,3,10,0,9,12,8,0,11,6,0,5,2] [] Required := by
  refine advance 1 3 ?_ step149083
  decide +kernel

theorem step110288 : Forces 14 118 13 [1,3,10,0,9,0,8,12,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step110289 : Forces 14 118 13 [1,3,10,0,9,0,8,0,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63460 : Forces 14 118 12 [1,3,10,0,9,0,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110286⟩, True.intro⟩, step110287⟩, True.intro⟩, step110288⟩, True.intro⟩, True.intro⟩, step110289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63461 : Forces 14 118 12 [1,3,10,0,9,0,8,0,0,6,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step33185 : Forces 14 118 11 [1,3,10,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step63457⟩, True.intro⟩, step63458⟩, True.intro⟩, step63459⟩, step63460⟩, True.intro⟩, step63461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63462 : Forces 14 118 12 [1,3,0,10,9,0,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step63463 : Forces 14 118 12 [1,3,11,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b5ca41ca9062873103186),(550,p 0xd9ab51b5ca41c99062873103186),(31,p 0x6cd5a8daa520e4c83143188),(168,p 0x6cd5a8caa4a0e4473143188),(321,p 0x6cd5a8aaa4a0e4473143188),(107,p 0x366ad4555210722398a),(31,p 0x548420398c),(382,p 0x8420318c)] ?_
  decide +kernel

theorem step63464 : Forces 14 118 12 [1,3,0,10,9,11,8,0,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step63465 : Forces 14 118 12 [1,3,0,10,9,0,8,11,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step63466 : Forces 14 118 12 [1,3,0,10,9,0,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step63467 : Forces 14 118 12 [1,3,0,10,9,0,8,0,0,6,11,5,2] [] Required := by
  refine priced 9 [(1,p 0xdaa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33186 : Forces 14 118 11 [1,3,0,10,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63463⟩, True.intro⟩, True.intro⟩, step63464⟩, True.intro⟩, step63465⟩, step63466⟩, True.intro⟩, step63467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63468 : Forces 14 118 12 [1,3,0,0,9,10,8,0,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step110290 : Forces 14 118 13 [1,3,11,0,9,10,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step110291 : Forces 14 118 13 [1,3,11,12,9,10,8,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step149084 : Forces 14 118 14 [1,3,11,0,9,10,8,12,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149085 : Forces 14 118 14 [1,3,11,13,9,10,8,12,0,6,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step149086 : Forces 14 118 14 [1,3,11,0,9,10,8,12,13,6,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step149087 : Forces 14 118 14 [1,3,11,0,9,10,8,12,0,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110292 : Forces 14 118 13 [1,3,11,0,9,10,8,12,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149086⟩, True.intro⟩, step149087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110293 : Forces 14 118 13 [1,3,11,0,9,10,8,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110294 : Forces 14 118 13 [1,3,11,0,9,10,8,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63469 : Forces 14 118 12 [1,3,11,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110292⟩, step110293⟩, True.intro⟩, step110294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110295 : Forces 14 118 13 [1,3,0,11,9,10,8,0,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step110296 : Forces 14 118 13 [1,3,12,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step110297 : Forces 14 118 13 [1,3,0,11,9,10,8,12,0,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step110298 : Forces 14 118 13 [1,3,0,11,9,10,8,0,12,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step110299 : Forces 14 118 13 [1,3,0,11,9,10,8,0,0,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63470 : Forces 14 118 12 [1,3,0,11,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110297⟩, step110298⟩, True.intro⟩, step110299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63471 : Forces 14 118 12 [1,3,0,0,9,10,8,11,0,6,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step110300 : Forces 14 118 13 [1,3,0,0,9,10,8,0,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step149088 : Forces 14 118 14 [1,3,12,0,9,10,8,0,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149089 : Forces 14 118 14 [1,3,12,13,9,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step167531 : Forces 14 118 15 [1,3,12,0,9,10,8,13,11,6,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step167532 : Forces 14 118 15 [1,3,12,14,9,10,8,13,11,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step167533 : Forces 14 118 15 [1,3,12,0,9,10,8,13,11,6,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step149090 : Forces 14 118 14 [1,3,12,0,9,10,8,13,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step167531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step167532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149091 : Forces 14 118 14 [1,3,12,0,9,10,8,0,11,6,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step110301 : Forces 14 118 13 [1,3,12,0,9,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149090⟩, True.intro⟩, True.intro⟩, step149091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110302 : Forces 14 118 13 [1,3,0,12,9,10,8,0,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step149092 : Forces 14 118 14 [1,3,0,0,9,10,8,12,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step149093 : Forces 14 118 14 [1,3,13,0,9,10,8,12,11,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step149094 : Forces 14 118 14 [1,3,0,13,9,10,8,12,11,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step149095 : Forces 14 118 14 [1,3,0,0,9,10,8,12,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110303 : Forces 14 118 13 [1,3,0,0,9,10,8,12,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149093⟩, step149094⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110304 : Forces 14 118 13 [1,3,0,0,9,10,8,0,11,6,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step63472 : Forces 14 118 12 [1,3,0,0,9,10,8,0,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110301⟩, step110302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110303⟩, True.intro⟩, True.intro⟩, step110304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63473 : Forces 14 118 12 [1,3,0,0,9,10,8,0,0,6,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step33187 : Forces 14 118 11 [1,3,0,0,9,10,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63469⟩, step63470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step63471⟩, step63472⟩, True.intro⟩, step63473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63474 : Forces 14 118 12 [1,3,0,0,9,0,8,10,0,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step110305 : Forces 14 118 13 [1,3,11,0,9,0,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step110306 : Forces 14 118 13 [1,3,11,12,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step149096 : Forces 14 118 14 [1,3,11,0,9,12,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149097 : Forces 14 118 14 [1,3,11,13,9,12,8,10,0,6,0,5,2] [] Required := by
  refine priced 10005 [(455,p 0x6cd5a8d96940a49c524c),(909,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step149098 : Forces 14 118 14 [1,3,11,0,9,12,8,10,13,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step149099 : Forces 14 118 14 [1,3,11,0,9,12,8,10,0,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110307 : Forces 14 118 13 [1,3,11,0,9,12,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149097⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149098⟩, True.intro⟩, step149099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110308 : Forces 14 118 13 [1,3,11,0,9,0,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110309 : Forces 14 118 13 [1,3,11,0,9,0,8,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63475 : Forces 14 118 12 [1,3,11,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110306⟩, True.intro⟩, step110307⟩, True.intro⟩, True.intro⟩, step110308⟩, True.intro⟩, step110309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110310 : Forces 14 118 13 [1,3,0,11,9,0,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step110311 : Forces 14 118 13 [1,3,12,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step110312 : Forces 14 118 13 [1,3,0,11,9,12,8,10,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step110313 : Forces 14 118 13 [1,3,0,11,9,0,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110314 : Forces 14 118 13 [1,3,0,11,9,0,8,10,0,6,12,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step63476 : Forces 14 118 12 [1,3,0,11,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110311⟩, True.intro⟩, True.intro⟩, step110312⟩, True.intro⟩, True.intro⟩, step110313⟩, True.intro⟩, step110314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110315 : Forces 14 118 13 [1,3,0,0,9,11,8,10,0,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step149100 : Forces 14 118 14 [1,3,12,0,9,11,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step149101 : Forces 14 118 14 [1,3,12,13,9,11,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step149102 : Forces 14 118 14 [1,3,12,0,9,11,8,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149103 : Forces 14 118 14 [1,3,12,0,9,11,8,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110316 : Forces 14 118 13 [1,3,12,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149102⟩, True.intro⟩, step149103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149104 : Forces 14 118 14 [1,3,0,12,9,11,8,10,0,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step149105 : Forces 14 118 14 [1,3,13,12,9,11,8,10,0,6,0,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step149106 : Forces 14 118 14 [1,3,0,12,9,11,8,10,13,6,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step149107 : Forces 14 118 14 [1,3,0,12,9,11,8,10,0,6,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step110317 : Forces 14 118 13 [1,3,0,12,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step149104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149105⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149106⟩, True.intro⟩, step149107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110318 : Forces 14 118 13 [1,3,0,0,9,11,8,10,12,6,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step110319 : Forces 14 118 13 [1,3,0,0,9,11,8,10,0,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63477 : Forces 14 118 12 [1,3,0,0,9,11,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step110315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110316⟩, step110317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110318⟩, True.intro⟩, step110319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110320 : Forces 14 118 13 [1,3,0,0,9,0,8,10,11,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step149108 : Forces 14 118 14 [1,3,12,0,9,0,8,10,11,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149109 : Forces 14 118 14 [1,3,12,13,9,0,8,10,11,6,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step149110 : Forces 14 118 14 [1,3,12,0,9,13,8,10,11,6,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step149111 : Forces 14 118 14 [1,3,12,0,9,0,8,10,11,6,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step110321 : Forces 14 118 13 [1,3,12,0,9,0,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step149108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149109⟩, True.intro⟩, step149110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110322 : Forces 14 118 13 [1,3,0,12,9,0,8,10,11,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step110323 : Forces 14 118 13 [1,3,0,0,9,12,8,10,11,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step110324 : Forces 14 118 13 [1,3,0,0,9,0,8,10,11,6,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step63478 : Forces 14 118 12 [1,3,0,0,9,0,8,10,11,6,0,5,2] [] Required := by
  refine splitGap ?_ step110320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110321⟩, step110322⟩, True.intro⟩, step110323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63479 : Forces 14 118 12 [1,3,0,0,9,0,8,10,0,6,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step33188 : Forces 14 118 11 [1,3,0,0,9,0,8,10,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step63474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63475⟩, step63476⟩, True.intro⟩, step63477⟩, True.intro⟩, True.intro⟩, step63478⟩, True.intro⟩, step63479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63480 : Forces 14 118 12 [1,3,0,0,9,0,8,0,10,6,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step110325 : Forces 14 118 13 [1,3,11,0,9,0,8,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step110326 : Forces 14 118 13 [1,3,11,12,9,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x6cd5a86ad254a41c99062873103186),(1,p 0x366ad431692a520e4c83143988),(1,p 0x366ad431692a520e4473143188),(1,p 0x366ad42d692a520e4473143188)] ?_
  decide +kernel

theorem step149112 : Forces 14 118 14 [1,3,11,0,9,12,8,0,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step149113 : Forces 14 118 14 [1,3,11,13,9,12,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step149114 : Forces 14 118 14 [1,3,11,0,9,12,8,13,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step149115 : Forces 14 118 14 [1,3,11,0,9,12,8,0,10,6,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step110327 : Forces 14 118 13 [1,3,11,0,9,12,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149114⟩, True.intro⟩, True.intro⟩, step149115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149116 : Forces 14 118 14 [1,3,11,0,9,0,8,12,10,6,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149117 : Forces 14 118 14 [1,3,11,13,9,0,8,12,10,6,0,5,2] [] Required := by
  refine collision 0 4 7 10 28 ?_
  decide +kernel

theorem step149118 : Forces 14 118 14 [1,3,11,0,9,13,8,12,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step149119 : Forces 14 118 14 [1,3,11,0,9,0,8,12,10,6,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step110328 : Forces 14 118 13 [1,3,11,0,9,0,8,12,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step149116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149117⟩, True.intro⟩, step149118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110329 : Forces 14 118 13 [1,3,11,0,9,0,8,0,10,6,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x2a520e44731468a41852082902),(1,p 0x2a520e44731458a41852082902),(3,p 0x22420e3c63142108)] ?_
  decide +kernel

theorem step63481 : Forces 14 118 12 [1,3,11,0,9,0,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110326⟩, True.intro⟩, step110327⟩, True.intro⟩, step110328⟩, True.intro⟩, True.intro⟩, step110329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63482 : Forces 14 118 12 [1,3,0,11,9,0,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step110330 : Forces 14 118 13 [1,3,0,0,9,11,8,0,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step110331 : Forces 14 118 13 [1,3,12,0,9,11,8,0,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110332 : Forces 14 118 13 [1,3,0,12,9,11,8,0,10,6,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step110333 : Forces 14 118 13 [1,3,0,0,9,11,8,12,10,6,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step110334 : Forces 14 118 13 [1,3,0,0,9,11,8,0,10,6,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step63483 : Forces 14 118 12 [1,3,0,0,9,11,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110331⟩, step110332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110333⟩, True.intro⟩, True.intro⟩, step110334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110335 : Forces 14 118 13 [1,3,0,0,9,0,8,11,10,6,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step110336 : Forces 14 118 13 [1,3,12,0,9,0,8,11,10,6,0,5,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step110337 : Forces 14 118 13 [1,3,0,12,9,0,8,11,10,6,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step110338 : Forces 14 118 13 [1,3,0,0,9,12,8,11,10,6,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step110339 : Forces 14 118 13 [1,3,0,0,9,0,8,11,10,6,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step63484 : Forces 14 118 12 [1,3,0,0,9,0,8,11,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step110335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110336⟩, step110337⟩, True.intro⟩, step110338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63485 : Forces 14 118 12 [1,3,0,0,9,0,8,0,10,6,11,5,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step33189 : Forces 14 118 11 [1,3,0,0,9,0,8,0,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step63480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63481⟩, step63482⟩, True.intro⟩, step63483⟩, True.intro⟩, step63484⟩, True.intro⟩, True.intro⟩, step63485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33190 : Forces 14 118 11 [1,3,0,0,9,0,8,0,0,6,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b5ca41c890628f2c518828c2),(666,p 0x154c841c78e628b1c318818c2),(667,p 0x1544841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step17619 : Forces 14 118 10 [1,3,0,0,9,0,8,0,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step33184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33185⟩, step33186⟩, True.intro⟩, step33187⟩, True.intro⟩, step33188⟩, step33189⟩, True.intro⟩, step33190⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
