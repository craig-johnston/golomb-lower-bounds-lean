import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18598 : Forces 14 118 10 [1,4,0,0,0,7,3,0,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c4a0c44f34518828c2),(2,p 0x1b6d554941c420c3cd24418820c2),(2,p 0xdaa9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step18599 : Forces 14 118 10 [1,4,9,0,0,7,3,0,0,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x5d54d12107162108),(1,p 0x5d52529162108)] ?_
  decide +kernel

theorem step18600 : Forces 14 118 10 [1,4,0,9,0,7,3,0,0,0,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step18601 : Forces 14 118 10 [1,4,0,0,9,7,3,0,0,0,0,6,2] [] Required := by
  refine priced 10003 [(222,p 0xdb6dae5a0e29061282913c718838c2),(445,p 0xdb6daa520e250610828f2c518828c2),(555,p 0x6d7553210710830b1c318818c2),(334,p 0x36baa890838b1c318818c2)] ?_
  decide +kernel

theorem step18602 : Forces 14 118 10 [1,4,0,0,0,7,3,9,0,0,0,6,2] [] Required := by
  refine priced 10003 [(133,p 0xdb6d96940a49c524c4d13c618830c2),(399,p 0xdb6b94940a49c524c44f24418820c2),(199,p 0xdb6a94940949c4a4c44f24418820c2),(365,p 0x6db54a4a04a4e3cd24418820c2),(200,p 0x6db5494a04a4e3cd24418820c2),(432,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step66731 : Forces 14 118 12 [1,4,0,0,0,7,3,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step113297 : Forces 14 118 13 [1,4,11,0,0,7,3,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step113298 : Forces 14 118 13 [1,4,11,12,0,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 10004 [(189,p 0x36d9aa497290714831320a40e51872883942),(1509,p 0x6d92949264a0e21061e2948),(566,p 0x5ca528294a)] ?_
  decide +kernel

theorem step113299 : Forces 14 118 13 [1,4,11,0,12,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0x36d9aa495290714830941478e41862083102),(1471,p 0xdaa529244841c2108),(294,p 0x2e529444841c2108)] ?_
  decide +kernel

theorem step113300 : Forces 14 118 13 [1,4,11,0,0,7,3,12,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step150495 : Forces 14 118 14 [1,4,11,0,0,7,3,0,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step168206 : Forces 14 118 15 [1,4,11,13,0,7,3,0,9,12,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168207 : Forces 14 118 15 [1,4,11,13,14,7,3,0,9,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step168208 : Forces 14 118 15 [1,4,11,13,0,7,3,14,9,12,0,6,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step168209 : Forces 14 118 15 [1,4,11,13,0,7,3,0,9,12,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step150496 : Forces 14 118 14 [1,4,11,13,0,7,3,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step168206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168207⟩, True.intro⟩, True.intro⟩, step168208⟩, True.intro⟩, True.intro⟩, step168209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168210 : Forces 14 118 15 [1,4,11,0,13,7,3,0,9,12,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168211 : Forces 14 118 15 [1,4,11,14,13,7,3,0,9,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step168212 : Forces 14 118 15 [1,4,11,0,13,7,3,14,9,12,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step168213 : Forces 14 118 15 [1,4,11,0,13,7,3,0,9,12,14,6,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step150497 : Forces 14 118 14 [1,4,11,0,13,7,3,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step168210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168212⟩, True.intro⟩, True.intro⟩, step168213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150498 : Forces 14 118 14 [1,4,11,0,0,7,3,13,9,12,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step150499 : Forces 14 118 14 [1,4,11,0,0,7,3,0,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step113301 : Forces 14 118 13 [1,4,11,0,0,7,3,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step150495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150496⟩, step150497⟩, True.intro⟩, True.intro⟩, step150498⟩, True.intro⟩, True.intro⟩, step150499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113302 : Forces 14 118 13 [1,4,11,0,0,7,3,0,9,0,12,6,2] [] Required := by
  refine priced 10002 [(714,p 0x192d49264a0e21061e58841842082102),(715,p 0x172949264a0e21061e58841842082102),(1428,p 0xa94a49121071a2108),(1429,p 0x294a162108)] ?_
  decide +kernel

theorem step66732 : Forces 14 118 12 [1,4,11,0,0,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step113297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113298⟩, step113299⟩, True.intro⟩, True.intro⟩, step113300⟩, True.intro⟩, step113301⟩, step113302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113303 : Forces 14 118 13 [1,4,0,11,0,7,3,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step150500 : Forces 14 118 14 [1,4,12,11,0,7,3,0,9,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa49729071283111ca40c51852882942),(2,p 0x6db29492a4a0e21061e3148),(2,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step150501 : Forces 14 118 14 [1,4,12,11,13,7,3,0,9,0,0,6,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step150502 : Forces 14 118 14 [1,4,12,11,0,7,3,13,9,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step168214 : Forces 14 118 15 [1,4,12,11,0,7,3,0,9,13,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168215 : Forces 14 118 15 [1,4,12,11,14,7,3,0,9,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a),(834,p 0x356b26420e)] ?_
  decide +kernel

theorem step168216 : Forces 14 118 15 [1,4,12,11,0,7,3,14,9,13,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step168217 : Forces 14 118 15 [1,4,12,11,0,7,3,0,9,13,14,6,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step150503 : Forces 14 118 14 [1,4,12,11,0,7,3,0,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step168214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168215⟩, True.intro⟩, True.intro⟩, step168216⟩, True.intro⟩, True.intro⟩, step168217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150504 : Forces 14 118 14 [1,4,12,11,0,7,3,0,9,0,13,6,2] [] Required := by
  refine priced 5 [(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step113304 : Forces 14 118 13 [1,4,12,11,0,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step150500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150501⟩, True.intro⟩, True.intro⟩, step150502⟩, True.intro⟩, step150503⟩, step150504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113305 : Forces 14 118 13 [1,4,0,11,12,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 49 [(1,p 0x36d9aa4972d0714830941442083c718838c2),(1,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0x1b6cc524a928389418420a2c418820c2),(3,p 0xdb65a924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step113306 : Forces 14 118 13 [1,4,0,11,0,7,3,12,9,0,0,6,2] [] Required := by
  refine priced 9999 [(58,p 0x36d9aa48b520528e29462649483c718838c2),(644,p 0xdb65a92294822394824418820c2),(760,p 0xdb6529229481e314824418820c2),(117,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step150505 : Forces 14 118 14 [1,4,0,11,0,7,3,0,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step168218 : Forces 14 118 15 [1,4,13,11,0,7,3,0,9,12,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168219 : Forces 14 118 15 [1,4,13,11,14,7,3,0,9,12,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step168220 : Forces 14 118 15 [1,4,13,11,0,7,3,14,9,12,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step177688 : Forces 14 118 16 [1,4,13,11,0,7,3,0,9,12,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1729071283111ca40c51852882942),(2,p 0x2a4a0e21061e3148),(2,p 0x4c841c314a)] ?_
  decide +kernel

theorem step177689 : Forces 14 118 16 [1,4,13,11,15,7,3,0,9,12,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step177690 : Forces 14 118 16 [1,4,13,11,0,7,3,15,9,12,14,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step168221 : Forces 14 118 15 [1,4,13,11,0,7,3,0,9,12,14,6,2] [] Required := by
  refine splitGap ?_ step177688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177689⟩, True.intro⟩, True.intro⟩, step177690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150506 : Forces 14 118 14 [1,4,13,11,0,7,3,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step168218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168219⟩, True.intro⟩, True.intro⟩, step168220⟩, True.intro⟩, True.intro⟩, step168221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150507 : Forces 14 118 14 [1,4,0,11,13,7,3,0,9,12,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step150508 : Forces 14 118 14 [1,4,0,11,0,7,3,13,9,12,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step150509 : Forces 14 118 14 [1,4,0,11,0,7,3,0,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step113307 : Forces 14 118 13 [1,4,0,11,0,7,3,0,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step150505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150506⟩, True.intro⟩, step150507⟩, True.intro⟩, True.intro⟩, step150508⟩, True.intro⟩, True.intro⟩, step150509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113308 : Forces 14 118 13 [1,4,0,11,0,7,3,0,9,0,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step66733 : Forces 14 118 12 [1,4,0,11,0,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step113303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113304⟩, True.intro⟩, step113305⟩, True.intro⟩, True.intro⟩, step113306⟩, True.intro⟩, step113307⟩, step113308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113309 : Forces 14 118 13 [1,4,0,0,11,7,3,0,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step113310 : Forces 14 118 13 [1,4,12,0,11,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 9999 [(588,p 0x36d9aa495290714830941478e41862083102),(1471,p 0xdaa529244841c2108),(294,p 0x2e529444841c2108)] ?_
  decide +kernel

theorem step113311 : Forces 14 118 13 [1,4,0,12,11,7,3,0,9,0,0,6,2] [] Required := by
  refine priced 49 [(1,p 0x36d9aa4972d0714830941442083c718838c2),(1,p 0x1b6cd524a948389418420a2c518828c2),(1,p 0x1b6cc524a928389418420a2c418820c2),(3,p 0xdb65a924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step113312 : Forces 14 118 13 [1,4,0,0,11,7,3,12,9,0,0,6,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step113313 : Forces 14 118 13 [1,4,0,0,11,7,3,0,9,12,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step113314 : Forces 14 118 13 [1,4,0,0,11,7,3,0,9,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step66734 : Forces 14 118 12 [1,4,0,0,11,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step113309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113310⟩, step113311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113312⟩, True.intro⟩, step113313⟩, step113314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66735 : Forces 14 118 12 [1,4,0,0,0,7,3,11,9,0,0,6,2] [] Required := by
  refine priced 10000 [(741,p 0x36d96a48a520528e44f24418820c2),(370,p 0x1b6ca524529044d24418820c2),(370,p 0x1b5ca52452903cd24418820c2),(371,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step113315 : Forces 14 118 13 [1,4,0,0,0,7,3,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150510 : Forces 14 118 14 [1,4,12,0,0,7,3,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step168222 : Forces 14 118 15 [1,4,12,13,0,7,3,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168223 : Forces 14 118 15 [1,4,12,13,14,7,3,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step168224 : Forces 14 118 15 [1,4,12,13,0,7,3,14,9,11,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step168225 : Forces 14 118 15 [1,4,12,13,0,7,3,0,9,11,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150511 : Forces 14 118 14 [1,4,12,13,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step168222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168223⟩, True.intro⟩, True.intro⟩, step168224⟩, True.intro⟩, True.intro⟩, step168225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150512 : Forces 14 118 14 [1,4,12,0,13,7,3,0,9,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step150513 : Forces 14 118 14 [1,4,12,0,0,7,3,13,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step168226 : Forces 14 118 15 [1,4,12,0,0,7,3,0,9,11,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x2e520e25062278c41852082902),(2,p 0x2a4a0e21061e68841842082102),(2,p 0x1321071a2108)] ?_
  decide +kernel

theorem step168227 : Forces 14 118 15 [1,4,12,14,0,7,3,0,9,11,13,6,2] [] Required := by
  refine collision 1 4 9 12 30 ?_
  decide +kernel

theorem step168228 : Forces 14 118 15 [1,4,12,0,14,7,3,0,9,11,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step168229 : Forces 14 118 15 [1,4,12,0,0,7,3,14,9,11,13,6,2] [] Required := by
  refine collision 5 8 9 11 24 ?_
  decide +kernel

theorem step150514 : Forces 14 118 14 [1,4,12,0,0,7,3,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step168226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168227⟩, step168228⟩, True.intro⟩, True.intro⟩, step168229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113316 : Forces 14 118 13 [1,4,12,0,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step150510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150511⟩, step150512⟩, True.intro⟩, True.intro⟩, step150513⟩, True.intro⟩, True.intro⟩, step150514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150515 : Forces 14 118 14 [1,4,0,12,0,7,3,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step168230 : Forces 14 118 15 [1,4,13,12,0,7,3,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168231 : Forces 14 118 15 [1,4,13,12,14,7,3,0,9,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step168232 : Forces 14 118 15 [1,4,13,12,0,7,3,14,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step168233 : Forces 14 118 15 [1,4,13,12,0,7,3,0,9,11,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150516 : Forces 14 118 14 [1,4,13,12,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step168230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168231⟩, True.intro⟩, True.intro⟩, step168232⟩, True.intro⟩, True.intro⟩, step168233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150517 : Forces 14 118 14 [1,4,0,12,13,7,3,0,9,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step150518 : Forces 14 118 14 [1,4,0,12,0,7,3,13,9,11,0,6,2] [] Required := by
  refine priced 10001 [(575,p 0x366ad435692639482c518828c2),(230,p 0x366ad42d691e31482c418820c2),(344,p 0x1b356a1e294824418820c2),(115,p 0x1b356a1e294824418818c2),(115,p 0x1b2d6a1e294824418818c2)] ?_
  decide +kernel

theorem step150519 : Forces 14 118 14 [1,4,0,12,0,7,3,0,9,11,13,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step113317 : Forces 14 118 13 [1,4,0,12,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step150515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150516⟩, True.intro⟩, step150517⟩, True.intro⟩, True.intro⟩, step150518⟩, True.intro⟩, True.intro⟩, step150519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150520 : Forces 14 118 14 [1,4,0,0,12,7,3,0,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step168234 : Forces 14 118 15 [1,4,13,0,12,7,3,0,9,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168235 : Forces 14 118 15 [1,4,13,14,12,7,3,0,9,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab49729071483094144208)] ?_
  decide +kernel

theorem step168236 : Forces 14 118 15 [1,4,13,0,12,7,3,14,9,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step168237 : Forces 14 118 15 [1,4,13,0,12,7,3,0,9,11,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step150521 : Forces 14 118 14 [1,4,13,0,12,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step168234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168236⟩, True.intro⟩, True.intro⟩, step168237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150522 : Forces 14 118 14 [1,4,0,13,12,7,3,0,9,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step150523 : Forces 14 118 14 [1,4,0,0,12,7,3,13,9,11,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step150524 : Forces 14 118 14 [1,4,0,0,12,7,3,0,9,11,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step113318 : Forces 14 118 13 [1,4,0,0,12,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step150520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150521⟩, step150522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150523⟩, True.intro⟩, True.intro⟩, step150524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113319 : Forces 14 118 13 [1,4,0,0,0,7,3,12,9,11,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad244f24418820c2)] ?_
  decide +kernel

theorem step113320 : Forces 14 118 13 [1,4,0,0,0,7,3,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step66736 : Forces 14 118 12 [1,4,0,0,0,7,3,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step113315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113316⟩, step113317⟩, step113318⟩, True.intro⟩, True.intro⟩, step113319⟩, True.intro⟩, True.intro⟩, step113320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113321 : Forces 14 118 13 [1,4,0,0,0,7,3,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step113322 : Forces 14 118 13 [1,4,12,0,0,7,3,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step113323 : Forces 14 118 13 [1,4,0,12,0,7,3,0,9,0,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step113324 : Forces 14 118 13 [1,4,0,0,12,7,3,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step113325 : Forces 14 118 13 [1,4,0,0,0,7,3,12,9,0,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x2e52923c91c318818c2)] ?_
  decide +kernel

theorem step113326 : Forces 14 118 13 [1,4,0,0,0,7,3,0,9,12,11,6,2] [] Required := by
  refine priced 9999 [(1000,p 0x54941c4a0c3cf24418820c2),(333,p 0x4c941c420c3cf24418820c2),(667,p 0x22420e3c91c318818c2)] ?_
  decide +kernel

theorem step66737 : Forces 14 118 12 [1,4,0,0,0,7,3,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step113321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113322⟩, step113323⟩, step113324⟩, True.intro⟩, True.intro⟩, step113325⟩, True.intro⟩, step113326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35051 : Forces 14 118 11 [1,4,0,0,0,7,3,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step66731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66732⟩, step66733⟩, step66734⟩, True.intro⟩, True.intro⟩, step66735⟩, True.intro⟩, step66736⟩, step66737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18603 : Forces 14 118 10 [1,4,0,0,0,7,3,0,9,0,0,6,2] [] Required := by
  refine advance 5 7 ?_ step35051
  decide +kernel

theorem step66738 : Forces 14 118 12 [1,4,0,0,0,7,3,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step113327 : Forces 14 118 13 [1,4,11,0,0,7,3,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step113328 : Forces 14 118 13 [1,4,11,12,0,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 10004 [(189,p 0x366ad46d7290714831320a40e51872883942),(566,p 0x6cd5a8aa64a0e21061e3148),(943,p 0x6cc5a8aa64a0e21061e2948)] ?_
  decide +kernel

theorem step150525 : Forces 14 118 14 [1,4,11,0,12,7,3,0,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step150526 : Forces 14 118 14 [1,4,11,13,12,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step150527 : Forces 14 118 14 [1,4,11,0,12,7,3,13,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step150528 : Forces 14 118 14 [1,4,11,0,12,7,3,0,13,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 22 ?_
  decide +kernel

theorem step150529 : Forces 14 118 14 [1,4,11,0,12,7,3,0,0,9,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step113329 : Forces 14 118 13 [1,4,11,0,12,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step150525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150526⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150527⟩, step150528⟩, True.intro⟩, step150529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113330 : Forces 14 118 13 [1,4,11,0,0,7,3,12,0,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step150530 : Forces 14 118 14 [1,4,11,0,0,7,3,0,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step168238 : Forces 14 118 15 [1,4,11,13,0,7,3,0,12,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168239 : Forces 14 118 15 [1,4,11,13,14,7,3,0,12,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step168240 : Forces 14 118 15 [1,4,11,13,0,7,3,14,12,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step168241 : Forces 14 118 15 [1,4,11,13,0,7,3,0,12,9,14,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step150531 : Forces 14 118 14 [1,4,11,13,0,7,3,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step168238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168239⟩, True.intro⟩, True.intro⟩, step168240⟩, True.intro⟩, True.intro⟩, step168241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168242 : Forces 14 118 15 [1,4,11,0,13,7,3,0,12,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168243 : Forces 14 118 15 [1,4,11,14,13,7,3,0,12,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step168244 : Forces 14 118 15 [1,4,11,0,13,7,3,14,12,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step168245 : Forces 14 118 15 [1,4,11,0,13,7,3,0,12,9,14,6,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step150532 : Forces 14 118 14 [1,4,11,0,13,7,3,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step168242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168244⟩, True.intro⟩, True.intro⟩, step168245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150533 : Forces 14 118 14 [1,4,11,0,0,7,3,13,12,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step150534 : Forces 14 118 14 [1,4,11,0,0,7,3,0,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step113331 : Forces 14 118 13 [1,4,11,0,0,7,3,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step150530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150531⟩, step150532⟩, True.intro⟩, True.intro⟩, step150533⟩, True.intro⟩, True.intro⟩, step150534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113332 : Forces 14 118 13 [1,4,11,0,0,7,3,0,0,9,12,6,2] [] Required := by
  refine priced 10001 [(1429,p 0xba64a0e21061e58841842082102),(1428,p 0x55121071e2108)] ?_
  decide +kernel

theorem step66739 : Forces 14 118 12 [1,4,11,0,0,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step113327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113328⟩, step113329⟩, True.intro⟩, True.intro⟩, step113330⟩, step113331⟩, True.intro⟩, step113332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113333 : Forces 14 118 13 [1,4,0,11,0,7,3,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step113334 : Forces 14 118 13 [1,4,12,11,0,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 10004 [(189,p 0x366ad46d7290714831320a40e51872883942),(566,p 0x6cd5a8aa64a0e21061e3148),(943,p 0x6cc5a8aa64a0e21061e2948)] ?_
  decide +kernel

theorem step113335 : Forces 14 118 13 [1,4,0,11,12,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1b356a36a948389418420a2c518828c2),(666,p 0xd9ab51554941c420c24418820c2)] ?_
  decide +kernel

theorem step113336 : Forces 14 118 13 [1,4,0,11,0,7,3,12,0,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a04a4e252622394824418820c2)] ?_
  decide +kernel

theorem step150535 : Forces 14 118 14 [1,4,0,11,0,7,3,0,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step168246 : Forces 14 118 15 [1,4,13,11,0,7,3,0,12,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168247 : Forces 14 118 15 [1,4,13,11,14,7,3,0,12,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step168248 : Forces 14 118 15 [1,4,13,11,0,7,3,14,12,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step168249 : Forces 14 118 15 [1,4,13,11,0,7,3,0,12,9,14,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step150536 : Forces 14 118 14 [1,4,13,11,0,7,3,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step168246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168247⟩, True.intro⟩, True.intro⟩, step168248⟩, True.intro⟩, True.intro⟩, step168249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150537 : Forces 14 118 14 [1,4,0,11,13,7,3,0,12,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step150538 : Forces 14 118 14 [1,4,0,11,0,7,3,13,12,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step150539 : Forces 14 118 14 [1,4,0,11,0,7,3,0,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step113337 : Forces 14 118 13 [1,4,0,11,0,7,3,0,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step150535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150536⟩, True.intro⟩, step150537⟩, True.intro⟩, True.intro⟩, step150538⟩, True.intro⟩, True.intro⟩, step150539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113338 : Forces 14 118 13 [1,4,0,11,0,7,3,0,0,9,12,6,2] [] Required := by
  refine priced 10002 [(556,p 0xcaa4a0e250622394824418820c2),(555,p 0xbaa4a0e21061e394824418820c2),(556,p 0xaa6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step66740 : Forces 14 118 12 [1,4,0,11,0,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step113333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113334⟩, True.intro⟩, step113335⟩, True.intro⟩, True.intro⟩, step113336⟩, step113337⟩, True.intro⟩, step113338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113339 : Forces 14 118 13 [1,4,0,0,11,7,3,0,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step113340 : Forces 14 118 13 [1,4,12,0,11,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 9998 [(476,p 0x366ad46d7290714830941488e41872083902),(714,p 0xd96b51544841c2108),(1191,p 0x18b59544841c2108)] ?_
  decide +kernel

theorem step113341 : Forces 14 118 13 [1,4,0,12,11,7,3,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(273,p 0x366ad46d7290714830941442083c718838c2),(383,p 0x1b356a32a948389418420a24418820c2),(601,p 0xd9ab5174c941c420c24418820c2)] ?_
  decide +kernel

theorem step113342 : Forces 14 118 13 [1,4,0,0,11,7,3,12,0,9,0,6,2] [] Required := by
  refine priced 10000 [(769,p 0x1b356a2e5250292712930f2c418820c2),(577,p 0xd9ab515292812938d24418820c2),(192,p 0x6cb5a8a9294091c318818c2),(193,p 0x316b1494891c318818c2)] ?_
  decide +kernel

theorem step113343 : Forces 14 118 13 [1,4,0,0,11,7,3,0,12,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step113344 : Forces 14 118 13 [1,4,0,0,11,7,3,0,0,9,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step66741 : Forces 14 118 12 [1,4,0,0,11,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step113339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113340⟩, step113341⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113342⟩, step113343⟩, True.intro⟩, step113344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66742 : Forces 14 118 12 [1,4,0,0,0,7,3,11,0,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c44f24418820c2),(1,p 0x366ad454a4a04a4e3cd24418820c2)] ?_
  decide +kernel

theorem step113345 : Forces 14 118 13 [1,4,0,0,0,7,3,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step150540 : Forces 14 118 14 [1,4,12,0,0,7,3,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step168250 : Forces 14 118 15 [1,4,12,13,0,7,3,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168251 : Forces 14 118 15 [1,4,12,13,14,7,3,0,11,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step168252 : Forces 14 118 15 [1,4,12,13,0,7,3,14,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step168253 : Forces 14 118 15 [1,4,12,13,0,7,3,0,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150541 : Forces 14 118 14 [1,4,12,13,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step168250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168251⟩, True.intro⟩, True.intro⟩, step168252⟩, True.intro⟩, True.intro⟩, step168253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150542 : Forces 14 118 14 [1,4,12,0,13,7,3,0,11,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step150543 : Forces 14 118 14 [1,4,12,0,0,7,3,13,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step150544 : Forces 14 118 14 [1,4,12,0,0,7,3,0,11,9,13,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x264a0e21061e58841842082102),(1428,p 0x1121071e2108)] ?_
  decide +kernel

theorem step113346 : Forces 14 118 13 [1,4,12,0,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step150540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step150541⟩, step150542⟩, True.intro⟩, True.intro⟩, step150543⟩, True.intro⟩, True.intro⟩, step150544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150545 : Forces 14 118 14 [1,4,0,12,0,7,3,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step168254 : Forces 14 118 15 [1,4,13,12,0,7,3,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step168255 : Forces 14 118 15 [1,4,13,12,14,7,3,0,11,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step168256 : Forces 14 118 15 [1,4,13,12,0,7,3,14,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step168257 : Forces 14 118 15 [1,4,13,12,0,7,3,0,11,9,14,6,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step150546 : Forces 14 118 14 [1,4,13,12,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step168254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168255⟩, True.intro⟩, True.intro⟩, step168256⟩, True.intro⟩, True.intro⟩, step168257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150547 : Forces 14 118 14 [1,4,0,12,13,7,3,0,11,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step150548 : Forces 14 118 14 [1,4,0,12,0,7,3,13,11,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step150549 : Forces 14 118 14 [1,4,0,12,0,7,3,0,11,9,13,6,2] [] Required := by
  refine priced 10001 [(526,p 0x2a4a0e25061e39482c418820c2),(527,p 0x2a4a0e25061e394824418820c2),(526,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step113347 : Forces 14 118 13 [1,4,0,12,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step150545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150546⟩, True.intro⟩, step150547⟩, True.intro⟩, True.intro⟩, step150548⟩, True.intro⟩, True.intro⟩, step150549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150550 : Forces 14 118 14 [1,4,0,0,12,7,3,0,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step168258 : Forces 14 118 15 [1,4,13,0,12,7,3,0,11,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step168259 : Forces 14 118 15 [1,4,13,14,12,7,3,0,11,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step168260 : Forces 14 118 15 [1,4,13,0,12,7,3,14,11,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step168261 : Forces 14 118 15 [1,4,13,0,12,7,3,0,11,9,14,6,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step150551 : Forces 14 118 14 [1,4,13,0,12,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step168258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168260⟩, True.intro⟩, True.intro⟩, step168261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150552 : Forces 14 118 14 [1,4,0,13,12,7,3,0,11,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a4a948389418420a34518828c2),(278,p 0xd9ab50d5a4a948389418420a24418820c2)] ?_
  decide +kernel

theorem step150553 : Forces 14 118 14 [1,4,0,0,12,7,3,13,11,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step150554 : Forces 14 118 14 [1,4,0,0,12,7,3,0,11,9,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step113348 : Forces 14 118 13 [1,4,0,0,12,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step150550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150551⟩, step150552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150553⟩, True.intro⟩, True.intro⟩, step150554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113349 : Forces 14 118 13 [1,4,0,0,0,7,3,12,11,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a85ad244f24418820c2)] ?_
  decide +kernel

theorem step113350 : Forces 14 118 13 [1,4,0,0,0,7,3,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step66743 : Forces 14 118 12 [1,4,0,0,0,7,3,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step113345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113346⟩, step113347⟩, step113348⟩, True.intro⟩, True.intro⟩, step113349⟩, True.intro⟩, True.intro⟩, step113350⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66744 : Forces 14 118 12 [1,4,0,0,0,7,3,0,0,9,11,6,2] [] Required := by
  refine priced 10000 [(714,p 0x1b54941c420c3cf24418820c2),(1429,p 0x154c841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step35052 : Forces 14 118 11 [1,4,0,0,0,7,3,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step66738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66739⟩, step66740⟩, step66741⟩, True.intro⟩, True.intro⟩, step66742⟩, step66743⟩, True.intro⟩, step66744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18604 : Forces 14 118 10 [1,4,0,0,0,7,3,0,0,9,0,6,2] [] Required := by
  refine advance 5 7 ?_ step35052
  decide +kernel

theorem step18605 : Forces 14 118 10 [1,4,0,0,0,7,3,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(1081,p 0x6d74c941c4a0c3cf24418820c2),(270,p 0x6d74c841c420c3cd24418820c2),(541,p 0x5d54c841c420c3c91c318818c2),(270,p 0x154c842069218c6),(541,p 0x4a52)] ?_
  decide +kernel

theorem step9459 : Forces 14 118 9 [1,4,0,0,0,7,3,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18599⟩, step18600⟩, step18601⟩, True.intro⟩, True.intro⟩, step18602⟩, step18603⟩, step18604⟩, step18605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3967 : Forces 14 118 8 [1,4,0,0,0,7,3,0,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9459
  decide +kernel

end Pure14L118
