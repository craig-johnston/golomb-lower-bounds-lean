import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29985 : Forces 14 118 11 [1,3,0,0,0,8,6,0,5,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step29986 : Forces 14 118 11 [1,3,10,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step55365 : Forces 14 118 12 [1,3,0,10,0,8,6,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55366 : Forces 14 118 12 [1,3,11,10,0,8,6,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step55367 : Forces 14 118 12 [1,3,0,10,11,8,6,0,5,0,0,7,2] [] Required := by
  refine priced 10001 [(286,p 0x36d9aa49b2d071483094144a083c718838c2),(571,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step55368 : Forces 14 118 12 [1,3,0,10,0,8,6,11,5,0,0,7,2] [] Required := by
  refine priced 10003 [(278,p 0x36d9aa48d5205a8e294626494834618830c2),(278,p 0xdb25a9229481e314824418820c2),(833,p 0xdae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step55369 : Forces 14 118 12 [1,3,0,10,0,8,6,0,5,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step95446 : Forces 14 118 13 [1,3,0,10,0,8,6,0,5,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95447 : Forces 14 118 13 [1,3,12,10,0,8,6,0,5,0,11,7,2] [] Required := by
  refine priced 10002 [(667,p 0xd9aa495250712830f1ca40a51852882942),(1333,p 0xb94a49325071a2948)] ?_
  decide +kernel

theorem step95448 : Forces 14 118 13 [1,3,0,10,12,8,6,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step95449 : Forces 14 118 13 [1,3,0,10,0,8,6,12,5,0,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step95450 : Forces 14 118 13 [1,3,0,10,0,8,6,0,5,12,11,7,2] [] Required := by
  refine priced 10000 [(256,p 0x2a520e25062239482c518828c2),(513,p 0x2a520e25061e39482c518828c2),(257,p 0x2a520e25061e394824418820c2),(256,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step55370 : Forces 14 118 12 [1,3,0,10,0,8,6,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step95446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95447⟩, True.intro⟩, step95448⟩, True.intro⟩, True.intro⟩, step95449⟩, True.intro⟩, step95450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29987 : Forces 14 118 11 [1,3,0,10,0,8,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55366⟩, True.intro⟩, step55367⟩, True.intro⟩, True.intro⟩, step55368⟩, True.intro⟩, step55369⟩, step55370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55371 : Forces 14 118 12 [1,3,0,0,10,8,6,0,5,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step55372 : Forces 14 118 12 [1,3,11,0,10,8,6,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step55373 : Forces 14 118 12 [1,3,0,11,10,8,6,0,5,0,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834518828c2),(1,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step55374 : Forces 14 118 12 [1,3,0,0,10,8,6,11,5,0,0,7,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step95451 : Forces 14 118 13 [1,3,0,0,10,8,6,0,5,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step95452 : Forces 14 118 13 [1,3,12,0,10,8,6,0,5,11,0,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step95453 : Forces 14 118 13 [1,3,0,12,10,8,6,0,5,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step95454 : Forces 14 118 13 [1,3,0,0,10,8,6,12,5,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step137540 : Forces 14 118 14 [1,3,0,0,10,8,6,0,5,11,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step137541 : Forces 14 118 14 [1,3,13,0,10,8,6,0,5,11,12,7,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step137542 : Forces 14 118 14 [1,3,0,13,10,8,6,0,5,11,12,7,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step137543 : Forces 14 118 14 [1,3,0,0,10,8,6,13,5,11,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step95455 : Forces 14 118 13 [1,3,0,0,10,8,6,0,5,11,12,7,2] [] Required := by
  refine splitGap ?_ step137540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137541⟩, step137542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55375 : Forces 14 118 12 [1,3,0,0,10,8,6,0,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step95451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95452⟩, step95453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95454⟩, True.intro⟩, True.intro⟩, step95455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55376 : Forces 14 118 12 [1,3,0,0,10,8,6,0,5,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step29988 : Forces 14 118 11 [1,3,0,0,10,8,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step55371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55372⟩, step55373⟩, True.intro⟩, True.intro⟩, True.intro⟩, step55374⟩, True.intro⟩, step55375⟩, step55376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29989 : Forces 14 118 11 [1,3,0,0,0,8,6,10,5,0,0,7,2] [] Required := by
  refine priced 9997 [(256,p 0x6db35491aa40d51c5a8c5533c718838c2),(342,p 0x1b6cb52452903cd24418820c2),(428,p 0x1b5ca52452903cd24418820c2),(512,p 0xdaa52923491c318818c2),(257,p 0xb5ac2108)] ?_
  decide +kernel

theorem step55377 : Forces 14 118 12 [1,3,0,0,0,8,6,0,5,10,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step55378 : Forces 14 118 12 [1,3,11,0,0,8,6,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step55379 : Forces 14 118 12 [1,3,0,11,0,8,6,0,5,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step95456 : Forces 14 118 13 [1,3,0,0,11,8,6,0,5,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step95457 : Forces 14 118 13 [1,3,12,0,11,8,6,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step95458 : Forces 14 118 13 [1,3,0,12,11,8,6,0,5,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step95459 : Forces 14 118 13 [1,3,0,0,11,8,6,12,5,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step95460 : Forces 14 118 13 [1,3,0,0,11,8,6,0,5,10,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step55380 : Forces 14 118 12 [1,3,0,0,11,8,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step95456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95457⟩, step95458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95459⟩, True.intro⟩, True.intro⟩, step95460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55381 : Forces 14 118 12 [1,3,0,0,0,8,6,11,5,10,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step55382 : Forces 14 118 12 [1,3,0,0,0,8,6,0,5,10,11,7,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c4a0c44f2c518828c2),(422,p 0x54a41c4a0c44f2c518828c2),(94,p 0x4c941c420c3cd24418820c2),(235,p 0x4c941c420c3cb24418820c2),(141,p 0x4c841c420c3c91c318818c2),(47,p 0x26420e3491c318818c2),(93,p 0x42102c91c318818c2)] ?_
  decide +kernel

theorem step29990 : Forces 14 118 11 [1,3,0,0,0,8,6,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step55377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55378⟩, step55379⟩, step55380⟩, True.intro⟩, True.intro⟩, step55381⟩, True.intro⟩, True.intro⟩, step55382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55383 : Forces 14 118 12 [1,3,0,0,0,8,6,0,5,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55384 : Forces 14 118 12 [1,3,11,0,0,8,6,0,5,0,10,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step95461 : Forces 14 118 13 [1,3,0,11,0,8,6,0,5,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step137544 : Forces 14 118 14 [1,3,12,11,0,8,6,0,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa49729071283111ca40c51852882942),(2,p 0x1b29492a4a0e21061e3148),(2,p 0x52944c841c314a)] ?_
  decide +kernel

theorem step137545 : Forces 14 118 14 [1,3,12,11,13,8,6,0,5,0,10,7,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step137546 : Forces 14 118 14 [1,3,12,11,0,8,6,13,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137547 : Forces 14 118 14 [1,3,12,11,0,8,6,0,5,13,10,7,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step95462 : Forces 14 118 13 [1,3,12,11,0,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137545⟩, True.intro⟩, True.intro⟩, step137546⟩, True.intro⟩, step137547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137548 : Forces 14 118 14 [1,3,0,11,12,8,6,0,5,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137549 : Forces 14 118 14 [1,3,13,11,12,8,6,0,5,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137550 : Forces 14 118 14 [1,3,0,11,12,8,6,13,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137551 : Forces 14 118 14 [1,3,0,11,12,8,6,0,5,13,10,7,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step95463 : Forces 14 118 13 [1,3,0,11,12,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step137548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137550⟩, True.intro⟩, step137551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95464 : Forces 14 118 13 [1,3,0,11,0,8,6,12,5,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step95465 : Forces 14 118 13 [1,3,0,11,0,8,6,0,5,12,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55385 : Forces 14 118 12 [1,3,0,11,0,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step95461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95462⟩, True.intro⟩, step95463⟩, True.intro⟩, True.intro⟩, step95464⟩, True.intro⟩, step95465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55386 : Forces 14 118 12 [1,3,0,0,11,8,6,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step55387 : Forces 14 118 12 [1,3,0,0,0,8,6,11,5,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step55388 : Forces 14 118 12 [1,3,0,0,0,8,6,0,5,11,10,7,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c4a0c44f2c518828c2),(357,p 0x4c941c420c3cb24418820c2),(358,p 0x4c941c420c3cb24318818c2)] ?_
  decide +kernel

theorem step29991 : Forces 14 118 11 [1,3,0,0,0,8,6,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step55383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55384⟩, step55385⟩, step55386⟩, True.intro⟩, True.intro⟩, step55387⟩, True.intro⟩, step55388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16205 : Forces 14 118 10 [1,3,0,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step29985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29986⟩, step29987⟩, step29988⟩, True.intro⟩, True.intro⟩, step29989⟩, True.intro⟩, step29990⟩, step29991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7869 : Forces 14 118 9 [1,3,0,0,0,8,6,0,5,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step16205
  decide +kernel

theorem step7870 : Forces 14 118 9 [1,3,0,0,0,0,6,8,5,0,0,7,2] [] Required := by
  refine priced 9999 [(256,p 0xdb66a922d4816a3934cf2c518828c2),(513,p 0xdb66a922d4814a3934cf2c518828c2),(128,p 0x6d7294914a4133cb24418820c2),(257,p 0x36a94a49134b24418820c2),(256,p 0xd94a50f2c91c318818c2),(128,p 0x2108)] ?_
  decide +kernel

theorem step7871 : Forces 14 118 9 [1,3,0,0,0,0,6,0,5,8,0,7,2] [] Required := by
  refine priced 9997 [(345,p 0xd9ab50d5a4b94839544f2c518828c2),(517,p 0xd9ab50d5a4a94839344f2c518828c2),(172,p 0xd9ab50d5a4a9483933cd2c418820c2),(173,p 0x2d6b10840f2c91c318818c2),(172,p 0x2d6b1e294a1c318818c2)] ?_
  decide +kernel

theorem step29992 : Forces 14 118 11 [1,3,0,0,0,0,6,0,5,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step29993 : Forces 14 118 11 [1,3,10,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine priced 8 [(1,p 0x325a924c941c79e58841842082102),(1,p 0xa94a49321071e5922106),(1,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step55389 : Forces 14 118 12 [1,3,0,10,0,0,6,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55390 : Forces 14 118 12 [1,3,11,10,0,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step95466 : Forces 14 118 13 [1,3,0,10,11,0,6,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95467 : Forces 14 118 13 [1,3,12,10,11,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137552 : Forces 14 118 14 [1,3,0,10,11,12,6,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137553 : Forces 14 118 14 [1,3,13,10,11,12,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137554 : Forces 14 118 14 [1,3,0,10,11,12,6,13,5,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step137555 : Forces 14 118 14 [1,3,0,10,11,12,6,0,5,13,8,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step95468 : Forces 14 118 13 [1,3,0,10,11,12,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137554⟩, True.intro⟩, step137555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95469 : Forces 14 118 13 [1,3,0,10,11,0,6,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95470 : Forces 14 118 13 [1,3,0,10,11,0,6,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55391 : Forces 14 118 12 [1,3,0,10,11,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95467⟩, True.intro⟩, True.intro⟩, step95468⟩, True.intro⟩, step95469⟩, True.intro⟩, step95470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55392 : Forces 14 118 12 [1,3,0,10,0,11,6,0,5,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step55393 : Forces 14 118 12 [1,3,0,10,0,0,6,11,5,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step55394 : Forces 14 118 12 [1,3,0,10,0,0,6,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step29994 : Forces 14 118 11 [1,3,0,10,0,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55390⟩, True.intro⟩, step55391⟩, step55392⟩, True.intro⟩, step55393⟩, True.intro⟩, step55394⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55395 : Forces 14 118 12 [1,3,0,0,10,0,6,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55396 : Forces 14 118 12 [1,3,11,0,10,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step95471 : Forces 14 118 13 [1,3,0,11,10,0,6,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95472 : Forces 14 118 13 [1,3,12,11,10,0,6,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137556 : Forces 14 118 14 [1,3,0,11,10,12,6,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137557 : Forces 14 118 14 [1,3,13,11,10,12,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137558 : Forces 14 118 14 [1,3,0,11,10,12,6,13,5,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step137559 : Forces 14 118 14 [1,3,0,11,10,12,6,0,5,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step95473 : Forces 14 118 13 [1,3,0,11,10,12,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137558⟩, True.intro⟩, step137559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95474 : Forces 14 118 13 [1,3,0,11,10,0,6,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95475 : Forces 14 118 13 [1,3,0,11,10,0,6,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55397 : Forces 14 118 12 [1,3,0,11,10,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95472⟩, True.intro⟩, True.intro⟩, step95473⟩, True.intro⟩, step95474⟩, True.intro⟩, step95475⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55398 : Forces 14 118 12 [1,3,0,0,10,11,6,0,5,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step55399 : Forces 14 118 12 [1,3,0,0,10,0,6,11,5,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step55400 : Forces 14 118 12 [1,3,0,0,10,0,6,0,5,11,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step29995 : Forces 14 118 11 [1,3,0,0,10,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55396⟩, step55397⟩, True.intro⟩, step55398⟩, True.intro⟩, step55399⟩, True.intro⟩, step55400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55401 : Forces 14 118 12 [1,3,0,0,0,10,6,0,5,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55402 : Forces 14 118 12 [1,3,11,0,0,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step95476 : Forces 14 118 13 [1,3,0,11,0,10,6,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95477 : Forces 14 118 13 [1,3,12,11,0,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137560 : Forces 14 118 14 [1,3,0,11,12,10,6,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137561 : Forces 14 118 14 [1,3,13,11,12,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163575 : Forces 14 118 15 [1,3,0,11,12,10,6,13,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163576 : Forces 14 118 15 [1,3,14,11,12,10,6,13,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163577 : Forces 14 118 15 [1,3,0,11,12,10,6,13,5,14,8,7,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step137562 : Forces 14 118 14 [1,3,0,11,12,10,6,13,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137563 : Forces 14 118 14 [1,3,0,11,12,10,6,0,5,13,8,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step95478 : Forces 14 118 13 [1,3,0,11,12,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137562⟩, True.intro⟩, step137563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95479 : Forces 14 118 13 [1,3,0,11,0,10,6,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95480 : Forces 14 118 13 [1,3,0,11,0,10,6,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55403 : Forces 14 118 12 [1,3,0,11,0,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95477⟩, True.intro⟩, step95478⟩, True.intro⟩, True.intro⟩, step95479⟩, True.intro⟩, step95480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95481 : Forces 14 118 13 [1,3,0,0,11,10,6,0,5,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95482 : Forces 14 118 13 [1,3,12,0,11,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137564 : Forces 14 118 14 [1,3,0,12,11,10,6,0,5,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137565 : Forces 14 118 14 [1,3,13,12,11,10,6,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163578 : Forces 14 118 15 [1,3,0,12,11,10,6,13,5,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163579 : Forces 14 118 15 [1,3,14,12,11,10,6,13,5,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163580 : Forces 14 118 15 [1,3,0,12,11,10,6,13,5,14,8,7,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step137566 : Forces 14 118 14 [1,3,0,12,11,10,6,13,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step163578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137567 : Forces 14 118 14 [1,3,0,12,11,10,6,0,5,13,8,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step95483 : Forces 14 118 13 [1,3,0,12,11,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step137564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137565⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137566⟩, True.intro⟩, step137567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95484 : Forces 14 118 13 [1,3,0,0,11,10,6,12,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95485 : Forces 14 118 13 [1,3,0,0,11,10,6,0,5,12,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55404 : Forces 14 118 12 [1,3,0,0,11,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step95481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95482⟩, step95483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95484⟩, True.intro⟩, step95485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55405 : Forces 14 118 12 [1,3,0,0,0,10,6,11,5,0,8,7,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step55406 : Forces 14 118 12 [1,3,0,0,0,10,6,0,5,11,8,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step29996 : Forces 14 118 11 [1,3,0,0,0,10,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step55401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55402⟩, step55403⟩, step55404⟩, True.intro⟩, True.intro⟩, step55405⟩, True.intro⟩, step55406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29997 : Forces 14 118 11 [1,3,0,0,0,0,6,10,5,0,8,7,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step29998 : Forces 14 118 11 [1,3,0,0,0,0,6,0,5,10,8,7,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16206 : Forces 14 118 10 [1,3,0,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step29992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29993⟩, step29994⟩, step29995⟩, step29996⟩, True.intro⟩, step29997⟩, True.intro⟩, step29998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7872 : Forces 14 118 9 [1,3,0,0,0,0,6,0,5,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step16206
  decide +kernel

theorem step3327 : Forces 14 118 8 [1,3,0,0,0,0,0,6,5,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd5245a9055344f34518828c2),(2,p 0x6db6ca52452904d13cd24418820c2),(2,p 0xdb6529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3328 : Forces 14 118 8 [1,3,7,0,0,0,0,6,5,0,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step7873 : Forces 14 118 9 [1,3,0,7,0,0,0,6,5,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a922d482a9a2394834518828c2),(2,p 0x36db6529229482689e314824418820c2),(2,p 0x1b6ca52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7874 : Forces 14 118 9 [1,3,8,7,0,0,0,6,5,0,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step7875 : Forces 14 118 9 [1,3,0,7,8,0,0,6,5,0,0,0,2] [] Required := by
  refine priced 10001 [(83,p 0x1b6db354916a4154c9314498834618830c2),(705,p 0x1b6db354916a4154c8314398834518828c2),(83,p 0x1b6db354916a4134c8314398834518828c2),(125,p 0x1b6d7294914a4134c731431882c518828c2)] ?_
  decide +kernel

theorem step7876 : Forces 14 118 9 [1,3,0,7,0,8,0,6,5,0,0,0,2] [] Required := by
  refine priced 10002 [(333,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db35491aa41528e622414834618830c2),(667,p 0x1b6d7294914a41320e61a314824418820c2),(1000,p 0x325ad6)] ?_
  decide +kernel

theorem step7877 : Forces 14 118 9 [1,3,0,7,0,0,8,6,5,0,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x1b6db35491aa40b51caa641482c518828c2),(513,p 0x1b6db354916a40a51c9a641482c518828c2),(513,p 0x6db5ca52489a294824418820c2),(128,p 0x6db54a524796294824418820c2),(213,p 0x325ad6)] ?_
  decide +kernel

theorem step7878 : Forces 14 118 9 [1,3,0,7,0,0,0,6,5,8,0,0,2] [] Required := by
  refine priced 10003 [(80,p 0x1b6cd5a86ad235682a9a6394834618830c2),(16,p 0x1b6cd5a86ad22d682a9a6394834618830c2),(605,p 0x1b6cd5a86ad22d682a9a2394834518828c2),(127,p 0xdb66ad431692699e31482c418820c2),(159,p 0xdb662d42d692699e294824418820c2),(32,p 0x1b356b2679a294824418820c2),(255,p 0x6cd5ac89e314a1c318818c2),(1401,p 0x6318)] ?_
  decide +kernel

theorem step7879 : Forces 14 118 9 [1,3,0,7,0,0,0,6,5,0,8,0,2] [] Required := by
  refine priced 10001 [(494,p 0x1b358b366a9235482e9a6414834618830c2),(123,p 0x1b358b366a922d482a99e31482c518828c2),(124,p 0x1b358b2e5a9229482699a314824418820c2),(370,p 0xd9ac59729492689a294824418820c2)] ?_
  decide +kernel

theorem step16207 : Forces 14 118 10 [1,3,0,7,0,0,0,6,5,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step16208 : Forces 14 118 10 [1,3,9,7,0,0,0,6,5,0,0,8,2] [] Required := by
  refine priced 9999 [(270,p 0x6db294914a41544d18a40a51852882942),(541,p 0x6db294914a41344d14a40a51852882942),(270,p 0x6d7294914a4133cd14a40a51852882942),(541,p 0xdaa529229482679a2948),(810,p 0x6ca52889e314a)] ?_
  decide +kernel

theorem step16209 : Forces 14 118 10 [1,3,0,7,9,0,0,6,5,0,0,8,2] [] Required := by
  refine priced 51 [(1,p 0x6db35491aa4174c9314498834618830c2),(3,p 0x6db354916a4154c8314398834518828c2),(1,p 0x6d7294914a41344731431882c518828c2),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step16210 : Forces 14 118 10 [1,3,0,7,0,9,0,6,5,0,0,8,2] [] Required := by
  refine priced 9997 [(341,p 0x6db35491aa41528e626414834618830c2),(38,p 0x6db35491aa41528e622394834618830c2),(151,p 0x6db354916a41524e622394834618830c2),(606,p 0x6d72d4914a41324e61a314824418820c2),(909,p 0x5ad6)] ?_
  decide +kernel

theorem step16211 : Forces 14 118 10 [1,3,0,7,0,0,9,6,5,0,0,8,2] [] Required := by
  refine priced 9997 [(238,p 0x6db35491aa40c51caa6494834618830c2),(476,p 0x6db354916a40a51c9a239482c518828c2),(476,p 0x1b54a52489a294824418820c2),(477,p 0x5ad6)] ?_
  decide +kernel

theorem step16212 : Forces 14 118 10 [1,3,0,7,0,0,0,6,5,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad235682eaa6394834618830c2),(1,p 0x6cd5a86ad235682aaa2314834518828c2),(1,p 0x89a294a1c318818c2)] ?_
  decide +kernel

theorem step95486 : Forces 14 118 13 [1,3,0,7,0,0,0,6,5,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step95487 : Forces 14 118 13 [1,3,12,7,0,0,0,6,5,0,9,8,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step95488 : Forces 14 118 13 [1,3,0,7,12,0,0,6,5,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step137568 : Forces 14 118 14 [1,3,0,7,0,12,0,6,5,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137569 : Forces 14 118 14 [1,3,13,7,0,12,0,6,5,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137570 : Forces 14 118 14 [1,3,0,7,13,12,0,6,5,0,9,8,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492639cc24418820c2)] ?_
  decide +kernel

theorem step137571 : Forces 14 118 14 [1,3,0,7,0,12,13,6,5,0,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137572 : Forces 14 118 14 [1,3,0,7,0,12,0,6,5,13,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95489 : Forces 14 118 13 [1,3,0,7,0,12,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step137568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137569⟩, True.intro⟩, step137570⟩, True.intro⟩, step137571⟩, True.intro⟩, True.intro⟩, step137572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137573 : Forces 14 118 14 [1,3,0,7,0,0,12,6,5,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step137574 : Forces 14 118 14 [1,3,13,7,0,0,12,6,5,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137575 : Forces 14 118 14 [1,3,0,7,13,0,12,6,5,0,9,8,2] [] Required := by
  refine priced 10002 [(625,p 0xd9aa48d5205a8e4c9314418834618830c2),(417,p 0x1729491e318a24418820c2)] ?_
  decide +kernel

theorem step163581 : Forces 14 118 15 [1,3,0,7,0,13,12,6,5,0,9,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163582 : Forces 14 118 15 [1,3,14,7,0,13,12,6,5,0,9,8,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174827 : Forces 14 118 16 [1,3,0,7,14,13,12,6,5,0,9,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174828 : Forces 14 118 16 [1,3,15,7,14,13,12,6,5,0,9,8,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174829 : Forces 14 118 16 [1,3,0,7,14,13,12,6,5,15,9,8,2] [] Required := by
  refine collision 3 6 9 13 34 ?_
  decide +kernel

theorem step163583 : Forces 14 118 15 [1,3,0,7,14,13,12,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step174827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174829⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163584 : Forces 14 118 15 [1,3,0,7,0,13,12,6,5,14,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137576 : Forces 14 118 14 [1,3,0,7,0,13,12,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step163581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163582⟩, True.intro⟩, step163583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137577 : Forces 14 118 14 [1,3,0,7,0,0,12,6,5,13,9,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step95490 : Forces 14 118 13 [1,3,0,7,0,0,12,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step137573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137574⟩, True.intro⟩, step137575⟩, step137576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95491 : Forces 14 118 13 [1,3,0,7,0,0,0,6,5,12,9,8,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55407 : Forces 14 118 12 [1,3,0,7,0,0,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step95486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95487⟩, True.intro⟩, step95488⟩, step95489⟩, step95490⟩, True.intro⟩, True.intro⟩, step95491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29999 : Forces 14 118 11 [1,3,0,7,0,0,0,6,5,0,9,8,2] [] Required := by
  refine advance 7 9 ?_ step55407
  decide +kernel

theorem step16213 : Forces 14 118 10 [1,3,0,7,0,0,0,6,5,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29999
  decide +kernel

theorem step7880 : Forces 14 118 9 [1,3,0,7,0,0,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step16207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16208⟩, True.intro⟩, step16209⟩, step16210⟩, step16211⟩, True.intro⟩, True.intro⟩, step16212⟩, step16213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3329 : Forces 14 118 8 [1,3,0,7,0,0,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7874⟩, True.intro⟩, step7875⟩, step7876⟩, step7877⟩, True.intro⟩, True.intro⟩, step7878⟩, step7879⟩, step7880⟩, True.intro⟩
  decide +kernel

theorem step3330 : Forces 14 118 8 [1,3,0,0,7,0,0,6,5,0,0,0,2] [] Required := by
  refine priced 10004 [(435,p 0x36db66a922d482a992628f34518828c2),(435,p 0x36db66a922d482a992628d34518828c2),(434,p 0x6db294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step7881 : Forces 14 118 9 [1,3,0,0,0,7,0,6,5,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a922d482a49cc44f34518828c2),(2,p 0x36db6529229482641cc3cd24418820c2),(2,p 0x6db294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7882 : Forces 14 118 9 [1,3,8,0,0,7,0,6,5,0,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step7883 : Forces 14 118 9 [1,3,0,8,0,7,0,6,5,0,0,0,2] [] Required := by
  refine priced 10002 [(333,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db35491aa41528e622414834618830c2),(667,p 0x1b6d7294914a41320e61a314824418820c2),(1000,p 0x325ad6)] ?_
  decide +kernel

theorem step7884 : Forces 14 118 9 [1,3,0,0,8,7,0,6,5,0,0,0,2] [] Required := by
  refine priced 10000 [(142,p 0x1b6db35491aa41728e614729134618830c2),(284,p 0x1b6db35491aa41524e612729134618830c2),(141,p 0x1b6db35491aa41524e612728f34618830c2),(142,p 0x1b6db354918a41524e612728d34618830c2),(497,p 0x1b6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step7885 : Forces 14 118 9 [1,3,0,0,0,7,8,6,5,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x1b6db35491aa40d51c6a8c5d544818840c2),(816,p 0x6db6ca52452903cd24418820c2),(409,p 0xdb652943491c318818c2)] ?_
  decide +kernel

theorem step7886 : Forces 14 118 9 [1,3,0,0,0,7,0,6,5,8,0,0,2] [] Required := by
  refine priced 10001 [(617,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(124,p 0x1b6cd5a86ad235682a51cc3cd34518828c2),(123,p 0x6db2d6a2a49cc34924418820c2)] ?_
  decide +kernel

theorem step16214 : Forces 14 118 10 [1,3,0,0,0,7,0,6,5,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16215 : Forces 14 118 10 [1,3,9,0,0,7,0,6,5,0,8,0,2] [] Required := by
  refine priced 10000 [(490,p 0xd9ac59b35491aa41524e62678c41862083102),(588,p 0xd9ac5972d4914a41320e61a58841842082102),(491,p 0x1b358b14a5111ce61a2108),(196,p 0x6cd62c52941ce71a2108)] ?_
  decide +kernel

theorem step16216 : Forces 14 118 10 [1,3,0,9,0,7,0,6,5,0,8,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac59b2d4914a41320e61a314824418820c2),(2,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step16217 : Forces 14 118 10 [1,3,0,0,9,7,0,6,5,0,8,0,2] [] Required := by
  refine priced 10003 [(741,p 0xd9ac59b35491aa41524e612728f34618830c2),(370,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step16218 : Forces 14 118 10 [1,3,0,0,0,7,9,6,5,0,8,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step16219 : Forces 14 118 10 [1,3,0,0,0,7,0,6,5,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16220 : Forces 14 118 10 [1,3,0,0,0,7,0,6,5,0,8,9,2] [] Required := by
  refine collision 7 9 11 13 11 ?_
  decide +kernel

theorem step7887 : Forces 14 118 9 [1,3,0,0,0,7,0,6,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step16214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16215⟩, step16216⟩, step16217⟩, True.intro⟩, step16218⟩, True.intro⟩, True.intro⟩, step16219⟩, True.intro⟩, step16220⟩, True.intro⟩
  decide +kernel

theorem step16221 : Forces 14 118 10 [1,3,0,0,0,7,0,6,5,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step16222 : Forces 14 118 10 [1,3,9,0,0,7,0,6,5,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step16223 : Forces 14 118 10 [1,3,0,9,0,7,0,6,5,0,0,8,2] [] Required := by
  refine priced 9997 [(341,p 0x6db35491aa41528e626414834618830c2),(38,p 0x6db35491aa41528e622394834618830c2),(151,p 0x6db354916a41524e622394834618830c2),(606,p 0x6d72d4914a41324e61a314824418820c2),(909,p 0x5ad6)] ?_
  decide +kernel

theorem step16224 : Forces 14 118 10 [1,3,0,0,9,7,0,6,5,0,0,8,2] [] Required := by
  refine priced 10003 [(24,p 0x6db35491aa41528e612729344718838c2),(663,p 0x6db35491aa41524e612728f34618830c2),(24,p 0x6db354916a41524e612728f34618830c2),(166,p 0x36b94a49324e60e728b1c318818c2),(284,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step16225 : Forces 14 118 10 [1,3,0,0,0,7,9,6,5,0,0,8,2] [] Required := by
  refine priced 10001 [(187,p 0x6db35491aa40c51c5a8c55344718838c2),(187,p 0x6db2d4914a40a51c528c4cd24418820c2),(654,p 0x1b6ca52452903cd24418820c2),(187,p 0x1b5ca52452903cd24418820c2),(280,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step16226 : Forces 14 118 10 [1,3,0,0,0,7,0,6,5,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x6cd5a86ad235682e51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34518828c2),(1,p 0x41ce2c91c318818c2)] ?_
  decide +kernel

theorem step95492 : Forces 14 118 13 [1,3,0,0,0,7,0,6,5,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step95493 : Forces 14 118 13 [1,3,12,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step137578 : Forces 14 118 14 [1,3,0,12,0,7,0,6,5,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137579 : Forces 14 118 14 [1,3,13,12,0,7,0,6,5,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163585 : Forces 14 118 15 [1,3,0,12,13,7,0,6,5,0,9,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163586 : Forces 14 118 15 [1,3,14,12,13,7,0,6,5,0,9,8,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163587 : Forces 14 118 15 [1,3,0,12,13,7,14,6,5,0,9,8,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163588 : Forces 14 118 15 [1,3,0,12,13,7,0,6,5,14,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step137580 : Forces 14 118 14 [1,3,0,12,13,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step163585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163587⟩, True.intro⟩, True.intro⟩, step163588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137581 : Forces 14 118 14 [1,3,0,12,0,7,13,6,5,0,9,8,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step137582 : Forces 14 118 14 [1,3,0,12,0,7,0,6,5,13,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95494 : Forces 14 118 13 [1,3,0,12,0,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step137578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137579⟩, True.intro⟩, step137580⟩, True.intro⟩, step137581⟩, True.intro⟩, True.intro⟩, step137582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95495 : Forces 14 118 13 [1,3,0,0,12,7,0,6,5,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step95496 : Forces 14 118 13 [1,3,0,0,0,7,12,6,5,0,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step95497 : Forces 14 118 13 [1,3,0,0,0,7,0,6,5,12,9,8,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55408 : Forces 14 118 12 [1,3,0,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step95492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95493⟩, step95494⟩, step95495⟩, True.intro⟩, step95496⟩, True.intro⟩, True.intro⟩, step95497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30000 : Forces 14 118 11 [1,3,0,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine advance 7 9 ?_ step55408
  decide +kernel

theorem step16227 : Forces 14 118 10 [1,3,0,0,0,7,0,6,5,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step30000
  decide +kernel

theorem step7888 : Forces 14 118 9 [1,3,0,0,0,7,0,6,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step16221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16222⟩, step16223⟩, step16224⟩, True.intro⟩, step16225⟩, True.intro⟩, True.intro⟩, step16226⟩, step16227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3331 : Forces 14 118 8 [1,3,0,0,0,7,0,6,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7882⟩, step7883⟩, step7884⟩, True.intro⟩, step7885⟩, True.intro⟩, True.intro⟩, step7886⟩, step7887⟩, step7888⟩, True.intro⟩
  decide +kernel

theorem step3332 : Forces 14 118 8 [1,3,0,0,0,0,7,6,5,0,0,0,2] [] Required := by
  refine priced 10000 [(156,p 0x36db66a9235481aa3954d33c618830c2),(52,p 0x36db66a922d4816a3934d12c518828c2),(261,p 0x36db66a922d4816a3934cf2c518828c2),(52,p 0x36db65a922d4814a3934cf2c518828c2),(521,p 0x1b6d7294914a4113cb24418820c2),(520,p 0xdb6a94a48f2cb1c318818c2),(157,p 0x1b2d6b162108)] ?_
  decide +kernel

theorem step3333 : Forces 14 118 8 [1,3,0,0,0,0,0,6,5,7,0,0,2] [] Required := by
  refine priced 23 [(1,p 0x36d9ab50d5a46ad05d54cf34618830c2),(1,p 0x36d9ab50d5a45ad055544d2c518828c2)] ?_
  decide +kernel

end Pure14L118
