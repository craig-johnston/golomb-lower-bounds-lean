import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9067 : Forces 14 118 9 [1,4,0,0,0,3,0,0,6,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step9068 : Forces 14 118 9 [1,4,8,0,0,3,0,0,6,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step34319 : Forces 14 118 11 [1,4,0,8,0,3,0,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step34320 : Forces 14 118 11 [1,4,10,8,0,3,0,0,6,0,0,7,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step34321 : Forces 14 118 11 [1,4,0,8,10,3,0,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(105,p 0x6db35492ea94730939449c83c718838c2),(70,p 0x6db35492ea92730839439c83c718838c2),(667,p 0x6db35492ea92730839439c834518828c2),(70,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step65508 : Forces 14 118 12 [1,4,0,8,0,3,10,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step65509 : Forces 14 118 12 [1,4,11,8,0,3,10,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(164,p 0x36d9aa49729071483111ca40e51862883142),(82,p 0x36d9aa495250712830f1ca40c51862883142),(902,p 0xdb65a9254941c4a0c3c62902946),(327,p 0x6d7294926420e21061a3148)] ?_
  decide +kernel

theorem step65510 : Forces 14 118 12 [1,4,0,8,11,3,10,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(189,p 0x36d9aa497290712830941442083c618830c2),(566,p 0x1b6cd524b948389418420a34518828c2),(188,p 0x1b6cd524a928389418420a34518828c2)] ?_
  decide +kernel

theorem step65511 : Forces 14 118 12 [1,4,0,8,0,3,10,11,6,0,0,7,2] [] Required := by
  refine priced 99 [(3,p 0x36d9aa48d5205a8e29462649483c618830c2),(8,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step65512 : Forces 14 118 12 [1,4,0,8,0,3,10,0,6,11,0,7,2] [] Required := by
  refine priced 9997 [(357,p 0x366ad435692e520e290622394834618830c2),(357,p 0x366ad435692e520e29061e394834518828c2),(179,p 0x366ad435692a4a0e25061e314824418820c2),(178,p 0x366ad42d692a4a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step112326 : Forces 14 118 13 [1,4,0,8,0,3,10,0,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112327 : Forces 14 118 13 [1,4,12,8,0,3,10,0,6,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step112328 : Forces 14 118 13 [1,4,0,8,12,3,10,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step112329 : Forces 14 118 13 [1,4,0,8,0,3,10,12,6,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step112330 : Forces 14 118 13 [1,4,0,8,0,3,10,0,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step65513 : Forces 14 118 12 [1,4,0,8,0,3,10,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step112326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112327⟩, True.intro⟩, step112328⟩, True.intro⟩, True.intro⟩, step112329⟩, True.intro⟩, step112330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34322 : Forces 14 118 11 [1,4,0,8,0,3,10,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step65508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65509⟩, True.intro⟩, step65510⟩, True.intro⟩, True.intro⟩, step65511⟩, True.intro⟩, step65512⟩, step65513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65514 : Forces 14 118 12 [1,4,0,8,0,3,0,10,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65515 : Forces 14 118 12 [1,4,11,8,0,3,0,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step65516 : Forces 14 118 12 [1,4,0,8,11,3,0,10,6,0,0,7,2] [] Required := by
  refine priced 10003 [(244,p 0x36d9aa48d520a94730939441c834618830c2),(244,p 0x36d9aa48b520a92730939441c834618830c2),(244,p 0x36d9aa48b520a92730939439c834618830c2),(1219,p 0xb94a50739c18c6)] ?_
  decide +kernel

theorem step65517 : Forces 14 118 12 [1,4,0,8,0,3,11,10,6,0,0,7,2] [] Required := by
  refine priced 99 [(3,p 0x36d9aa48d5205a8e29462649483c618830c2),(8,p 0xdb6529229481e314824418820c2),(2,p 0x6d729491a314824418820c2)] ?_
  decide +kernel

theorem step65518 : Forces 14 118 12 [1,4,0,8,0,3,0,10,6,11,0,7,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step112331 : Forces 14 118 13 [1,4,0,8,0,3,0,10,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112332 : Forces 14 118 13 [1,4,12,8,0,3,0,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step112333 : Forces 14 118 13 [1,4,0,8,12,3,0,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step112334 : Forces 14 118 13 [1,4,0,8,0,3,12,10,6,0,11,7,2] [] Required := by
  refine priced 9996 [(270,p 0xd9aa48d5205a8e29462649483c618830c2),(946,p 0x325a9229481e314824418820c2),(135,p 0x1529491e314824418820c2)] ?_
  decide +kernel

theorem step112335 : Forces 14 118 13 [1,4,0,8,0,3,0,10,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step65519 : Forces 14 118 12 [1,4,0,8,0,3,0,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step112331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112332⟩, True.intro⟩, step112333⟩, True.intro⟩, step112334⟩, True.intro⟩, True.intro⟩, step112335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34323 : Forces 14 118 11 [1,4,0,8,0,3,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step65514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65515⟩, True.intro⟩, step65516⟩, True.intro⟩, step65517⟩, True.intro⟩, True.intro⟩, step65518⟩, step65519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34324 : Forces 14 118 11 [1,4,0,8,0,3,0,0,6,10,0,7,2] [] Required := by
  refine priced 10001 [(471,p 0x6cd5a86ad25d528e622394834618830c2),(262,p 0x6cd5a86ad255324e61e39482c418820c2),(366,p 0x6cd5a85ad255324e61e314824418820c2),(53,p 0x6cd5a85ad24d11ce61a314824418820c2)] ?_
  decide +kernel

theorem step65520 : Forces 14 118 12 [1,4,0,8,0,3,0,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65521 : Forces 14 118 12 [1,4,11,8,0,3,0,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step65522 : Forces 14 118 12 [1,4,0,8,11,3,0,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step112336 : Forces 14 118 13 [1,4,0,8,0,3,11,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112337 : Forces 14 118 13 [1,4,12,8,0,3,11,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112338 : Forces 14 118 13 [1,4,0,8,12,3,11,0,6,0,10,7,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa4972907128308414420834618830c2),(454,p 0x6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step112339 : Forces 14 118 13 [1,4,0,8,0,3,11,12,6,0,10,7,2] [] Required := by
  refine priced 4999 [(64,p 0xd9aa48c520528e294626414834618830c2),(513,p 0x365a9229481e394824418820c2),(192,p 0x1729491e314824418820c2)] ?_
  decide +kernel

theorem step112340 : Forces 14 118 13 [1,4,0,8,0,3,11,0,6,12,10,7,2] [] Required := by
  refine priced 10001 [(113,p 0x36520e29062a394834618830c2),(440,p 0x2e520e250622394834518828c2),(11,p 0x2a4a0e210622314824418820c2),(599,p 0x2a4a0e21061e314824418820c2),(11,p 0x2a420e21061e294824318818c2),(180,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step65523 : Forces 14 118 12 [1,4,0,8,0,3,11,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step112336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112337⟩, True.intro⟩, step112338⟩, True.intro⟩, True.intro⟩, step112339⟩, True.intro⟩, step112340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65524 : Forces 14 118 12 [1,4,0,8,0,3,0,11,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step65525 : Forces 14 118 12 [1,4,0,8,0,3,0,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step34325 : Forces 14 118 11 [1,4,0,8,0,3,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step65520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65521⟩, True.intro⟩, step65522⟩, True.intro⟩, step65523⟩, step65524⟩, True.intro⟩, step65525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18248 : Forces 14 118 10 [1,4,0,8,0,3,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step34319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34320⟩, True.intro⟩, step34321⟩, True.intro⟩, step34322⟩, step34323⟩, True.intro⟩, step34324⟩, step34325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9069 : Forces 14 118 9 [1,4,0,8,0,3,0,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18248
  decide +kernel

theorem step9070 : Forces 14 118 9 [1,4,0,0,8,3,0,0,6,0,0,7,2] [] Required := by
  refine priced 9999 [(357,p 0xdb66a926d524e612728f34618830c2),(357,p 0xdb66a925d524e612728f34518828c2),(715,p 0xdaa52924cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step34326 : Forces 14 118 11 [1,4,0,0,0,3,8,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step112341 : Forces 14 118 13 [1,4,10,0,0,3,8,0,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step112342 : Forces 14 118 13 [1,4,10,12,0,3,8,0,6,0,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x36d9aa49729071483131ca40e51862883142),(2,p 0x6d72949264a0e25061e3148),(1,p 0x5ca5284210),(6,p 0x2e5294)] ?_
  decide +kernel

theorem step112343 : Forces 14 118 13 [1,4,10,0,12,3,8,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step112344 : Forces 14 118 13 [1,4,10,0,0,3,8,12,6,0,0,7,2] [] Required := by
  refine priced 10000 [(370,p 0xdb6529229482268841842082102),(741,p 0xdb6529229481e68841842082102),(370,p 0xdae529229481e68841842082102),(371,p 0x6d529491a2108),(370,p 0x5d529491a2108),(371,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step112345 : Forces 14 118 13 [1,4,10,0,0,3,8,0,6,12,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad42d692a4a0e25061e68841842082102),(2,p 0x5ad621081a2108)] ?_
  decide +kernel

theorem step112346 : Forces 14 118 13 [1,4,10,0,0,3,8,0,6,0,12,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step65526 : Forces 14 118 12 [1,4,10,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step112341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112342⟩, step112343⟩, True.intro⟩, True.intro⟩, step112344⟩, True.intro⟩, step112345⟩, step112346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34327 : Forces 14 118 11 [1,4,10,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine advance 5 7 ?_ step65526
  decide +kernel

theorem step34328 : Forces 14 118 11 [1,4,0,10,0,3,8,0,6,0,0,7,2] [] Required := by
  refine priced 10002 [(323,p 0x6db35492e520e29062639483c618830c2),(322,p 0x6db2d492a4a0e25061e394824418820c2),(645,p 0x6db2d49264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step34329 : Forces 14 118 11 [1,4,0,0,10,3,8,0,6,0,0,7,2] [] Required := by
  refine priced 5002 [(435,p 0x6db35492a520e250612828f34518828c2),(217,p 0x1b5ca52499083891c318818c2)] ?_
  decide +kernel

theorem step34330 : Forces 14 118 11 [1,4,0,0,0,3,8,10,6,0,0,7,2] [] Required := by
  refine priced 9998 [(172,p 0x6db35491aa40b51c5a8c5533c718838c2),(173,p 0x6db2d4914a40a51c528c4cf2c418820c2),(862,p 0x1b6ca52452903cd24418820c2),(345,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34331 : Forces 14 118 11 [1,4,0,0,0,3,8,0,6,10,0,7,2] [] Required := by
  refine priced 10001 [(362,p 0x6cd5a86ad25ca41c520c4cf3c618830c2),(73,p 0x6cd5a86ad25ca41c520c4cf34518828c2),(217,p 0x6cd5a86ad254941c4a0c3cd24418820c2),(435,p 0x6cd5a862d254941c4a0c3cd24418820c2),(217,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step112347 : Forces 14 118 13 [1,4,0,0,0,3,8,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step112348 : Forces 14 118 13 [1,4,12,0,0,3,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112349 : Forces 14 118 13 [1,4,0,12,0,3,8,0,6,0,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1b2d49264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step150090 : Forces 14 118 14 [1,4,0,0,12,3,8,0,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step150091 : Forces 14 118 14 [1,4,13,0,12,3,8,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150092 : Forces 14 118 14 [1,4,0,13,12,3,8,0,6,0,10,7,2] [] Required := by
  refine priced 10002 [(222,p 0xd9aa497290714830941442083c618830c2),(222,p 0x6cd524b94838a4184a0a3c618830c2),(223,p 0x6cd524b94838a4184a0a34618830c2),(222,p 0x6cd524a928389418420a2c418820c2)] ?_
  decide +kernel

theorem step150093 : Forces 14 118 14 [1,4,0,0,12,3,8,13,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step150094 : Forces 14 118 14 [1,4,0,0,12,3,8,0,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step112350 : Forces 14 118 13 [1,4,0,0,12,3,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step150090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150091⟩, step150092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150093⟩, True.intro⟩, step150094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112351 : Forces 14 118 13 [1,4,0,0,0,3,8,12,6,0,10,7,2] [] Required := by
  refine priced 10002 [(952,p 0x6cb524529044f24418820c2),(477,p 0x6ca52452903cd24418820c2),(476,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step112352 : Forces 14 118 13 [1,4,0,0,0,3,8,0,6,12,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x54941c420c3cd24418820c2)] ?_
  decide +kernel

theorem step65527 : Forces 14 118 12 [1,4,0,0,0,3,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step112347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112348⟩, step112349⟩, step112350⟩, True.intro⟩, True.intro⟩, step112351⟩, True.intro⟩, step112352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34332 : Forces 14 118 11 [1,4,0,0,0,3,8,0,6,0,10,7,2] [] Required := by
  refine advance 5 7 ?_ step65527
  decide +kernel

theorem step18249 : Forces 14 118 10 [1,4,0,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step34326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34327⟩, step34328⟩, step34329⟩, True.intro⟩, True.intro⟩, step34330⟩, True.intro⟩, step34331⟩, step34332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9071 : Forces 14 118 9 [1,4,0,0,0,3,8,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18249
  decide +kernel

theorem step34333 : Forces 14 118 11 [1,4,0,0,0,3,0,8,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step34334 : Forces 14 118 11 [1,4,10,0,0,3,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step65528 : Forces 14 118 12 [1,4,0,10,0,3,0,8,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step65529 : Forces 14 118 12 [1,4,11,10,0,3,0,8,6,0,0,7,2] [] Required := by
  refine priced 10006 [(455,p 0x36d9aa48d520a9473131ca40c51862883142),(909,p 0x6d7294914a41320e61a3148)] ?_
  decide +kernel

theorem step65530 : Forces 14 118 12 [1,4,0,10,11,3,0,8,6,0,0,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step65531 : Forces 14 118 12 [1,4,0,10,0,3,11,8,6,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step65532 : Forces 14 118 12 [1,4,0,10,0,3,0,8,6,11,0,7,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad435691ab41528e622414834618830c2),(370,p 0x1b356a16b49320e61a314824418820c2),(185,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step112353 : Forces 14 118 13 [1,4,0,10,0,3,0,8,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112354 : Forces 14 118 13 [1,4,12,10,0,3,0,8,6,0,11,7,2] [] Required := by
  refine priced 10006 [(455,p 0xd9aa48d520a9473131ca40c51862883142),(909,p 0x17294914a41320e61a3148)] ?_
  decide +kernel

theorem step112355 : Forces 14 118 13 [1,4,0,10,12,3,0,8,6,0,11,7,2] [] Required := by
  refine priced 25 [(1,p 0xd9aa48d520a92730939449c83c618830c2),(1,p 0xd9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step112356 : Forces 14 118 13 [1,4,0,10,0,3,12,8,6,0,11,7,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step112357 : Forces 14 118 13 [1,4,0,10,0,3,0,8,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step65533 : Forces 14 118 12 [1,4,0,10,0,3,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step112353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112354⟩, True.intro⟩, step112355⟩, True.intro⟩, step112356⟩, True.intro⟩, True.intro⟩, step112357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34335 : Forces 14 118 11 [1,4,0,10,0,3,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step65528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65529⟩, True.intro⟩, step65530⟩, True.intro⟩, step65531⟩, True.intro⟩, True.intro⟩, step65532⟩, step65533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34336 : Forces 14 118 11 [1,4,0,0,10,3,0,8,6,0,0,7,2] [] Required := by
  refine priced 10002 [(118,p 0x6db35491aa41728e614729134618830c2),(411,p 0x6db35491aa41524e612729134618830c2),(118,p 0x6db35491aa41524e612728f34618830c2),(59,p 0x6db35491aa41524e612728d34518828c2),(470,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step34337 : Forces 14 118 11 [1,4,0,0,0,3,10,8,6,0,0,7,2] [] Required := by
  refine priced 9998 [(172,p 0x6db35491aa40b51c5a8c5533c718838c2),(173,p 0x6db2d4914a40a51c528c4cf2c418820c2),(862,p 0x1b6ca52452903cd24418820c2),(345,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step34338 : Forces 14 118 11 [1,4,0,0,0,3,0,8,6,10,0,7,2] [] Required := by
  refine priced 10001 [(435,p 0x6cd5a86ad235682e51cc4d134618830c2),(217,p 0x6cd5a86ad235682a51cc44d34618830c2),(109,p 0x6cd5a86ad22d682649cc3cd24418820c2),(163,p 0x1b2d6a2649cc34924418820c2)] ?_
  decide +kernel

theorem step65534 : Forces 14 118 12 [1,4,0,0,0,3,0,8,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step112358 : Forces 14 118 13 [1,4,11,0,0,3,0,8,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e62278c41852082902),(2,p 0x1b294914a41320e61e68841842082102),(2,p 0x14a5111ce61a2108)] ?_
  decide +kernel

theorem step150095 : Forces 14 118 14 [1,4,11,12,0,3,0,8,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step150096 : Forces 14 118 14 [1,4,11,12,13,3,0,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step150097 : Forces 14 118 14 [1,4,11,12,0,3,13,8,6,0,10,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step150098 : Forces 14 118 14 [1,4,11,12,0,3,0,8,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step112359 : Forces 14 118 13 [1,4,11,12,0,3,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step150095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150096⟩, True.intro⟩, step150097⟩, True.intro⟩, True.intro⟩, step150098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112360 : Forces 14 118 13 [1,4,11,0,12,3,0,8,6,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step112361 : Forces 14 118 13 [1,4,11,0,0,3,12,8,6,0,10,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step112362 : Forces 14 118 13 [1,4,11,0,0,3,0,8,6,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step65535 : Forces 14 118 12 [1,4,11,0,0,3,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step112358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step112359⟩, step112360⟩, True.intro⟩, step112361⟩, True.intro⟩, True.intro⟩, step112362⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112363 : Forces 14 118 13 [1,4,0,11,0,3,0,8,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112364 : Forces 14 118 13 [1,4,12,11,0,3,0,8,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step112365 : Forces 14 118 13 [1,4,0,11,12,3,0,8,6,0,10,7,2] [] Required := by
  refine priced 9996 [(333,p 0xd9aa48d520b94730939449c834618830c2),(500,p 0xd9aa48b520992730939439c834618830c2)] ?_
  decide +kernel

theorem step112366 : Forces 14 118 13 [1,4,0,11,0,3,12,8,6,0,10,7,2] [] Required := by
  refine priced 9996 [(270,p 0xd9aa48d5205a8e29462649483c618830c2),(946,p 0x325a9229481e314824418820c2),(135,p 0x1529491e314824418820c2)] ?_
  decide +kernel

theorem step112367 : Forces 14 118 13 [1,4,0,11,0,3,0,8,6,12,10,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65536 : Forces 14 118 12 [1,4,0,11,0,3,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step112363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112364⟩, True.intro⟩, step112365⟩, True.intro⟩, step112366⟩, True.intro⟩, True.intro⟩, step112367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65537 : Forces 14 118 12 [1,4,0,0,11,3,0,8,6,0,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step65538 : Forces 14 118 12 [1,4,0,0,0,3,11,8,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step65539 : Forces 14 118 12 [1,4,0,0,0,3,0,8,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step34339 : Forces 14 118 11 [1,4,0,0,0,3,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step65534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65535⟩, step65536⟩, step65537⟩, True.intro⟩, step65538⟩, True.intro⟩, True.intro⟩, step65539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18250 : Forces 14 118 10 [1,4,0,0,0,3,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step34333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34334⟩, step34335⟩, step34336⟩, True.intro⟩, step34337⟩, True.intro⟩, True.intro⟩, step34338⟩, step34339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9072 : Forces 14 118 9 [1,4,0,0,0,3,0,8,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step18250
  decide +kernel

theorem step9073 : Forces 14 118 9 [1,4,0,0,0,3,0,0,6,8,0,7,2] [] Required := by
  refine priced 10006 [(463,p 0xd9ab50d5a4caa51cc4cf34618830c2),(93,p 0xd9ab50d5a4baa51cc44f34618830c2),(185,p 0xd9ab50d5a4aa649cc3cd24418820c2),(92,p 0xd9ab50d5a4aa641cc3cd24418820c2),(186,p 0xd9ab50c5a4aa641cc3cd24418820c2),(462,p 0x739c18c6)] ?_
  decide +kernel

theorem step34340 : Forces 14 118 11 [1,4,0,0,0,3,0,0,6,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step34341 : Forces 14 118 11 [1,4,10,0,0,3,0,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step65540 : Forces 14 118 12 [1,4,0,10,0,3,0,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step65541 : Forces 14 118 12 [1,4,11,10,0,3,0,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65542 : Forces 14 118 12 [1,4,0,10,11,3,0,0,6,0,8,7,2] [] Required := by
  refine priced 10000 [(455,p 0x1b35492ea92730939441c834618830c2),(454,p 0x1b35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step112368 : Forces 14 118 13 [1,4,0,10,0,3,11,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112369 : Forces 14 118 13 [1,4,12,10,0,3,11,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112370 : Forces 14 118 13 [1,4,0,10,12,3,11,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step150099 : Forces 14 118 14 [1,4,0,10,0,3,11,12,6,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step150100 : Forces 14 118 14 [1,4,13,10,0,3,11,12,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150101 : Forces 14 118 14 [1,4,0,10,13,3,11,12,6,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step150102 : Forces 14 118 14 [1,4,0,10,0,3,11,12,6,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step112371 : Forces 14 118 13 [1,4,0,10,0,3,11,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step150099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150100⟩, True.intro⟩, step150101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step150102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112372 : Forces 14 118 13 [1,4,0,10,0,3,11,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step65543 : Forces 14 118 12 [1,4,0,10,0,3,11,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step112368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112369⟩, True.intro⟩, step112370⟩, True.intro⟩, True.intro⟩, step112371⟩, True.intro⟩, step112372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65544 : Forces 14 118 12 [1,4,0,10,0,3,0,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step65545 : Forces 14 118 12 [1,4,0,10,0,3,0,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34342 : Forces 14 118 11 [1,4,0,10,0,3,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step65540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65541⟩, True.intro⟩, step65542⟩, True.intro⟩, step65543⟩, step65544⟩, True.intro⟩, step65545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65546 : Forces 14 118 12 [1,4,0,0,10,3,0,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step65547 : Forces 14 118 12 [1,4,11,0,10,3,0,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step65548 : Forces 14 118 12 [1,4,0,11,10,3,0,0,6,0,8,7,2] [] Required := by
  refine priced 10000 [(455,p 0x1b35492ea92730939441c834618830c2),(454,p 0x1b35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step112373 : Forces 14 118 13 [1,4,0,0,10,3,11,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step112374 : Forces 14 118 13 [1,4,12,0,10,3,11,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112375 : Forces 14 118 13 [1,4,0,12,10,3,11,0,6,0,8,7,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa4972907128309414420834618830c2),(454,p 0x6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step112376 : Forces 14 118 13 [1,4,0,0,10,3,11,12,6,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step112377 : Forces 14 118 13 [1,4,0,0,10,3,11,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step65549 : Forces 14 118 12 [1,4,0,0,10,3,11,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step112373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112374⟩, step112375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112376⟩, True.intro⟩, step112377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65550 : Forces 14 118 12 [1,4,0,0,10,3,0,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step65551 : Forces 14 118 12 [1,4,0,0,10,3,0,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34343 : Forces 14 118 11 [1,4,0,0,10,3,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step65546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65547⟩, step65548⟩, True.intro⟩, True.intro⟩, step65549⟩, step65550⟩, True.intro⟩, step65551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65552 : Forces 14 118 12 [1,4,0,0,0,3,10,0,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step65553 : Forces 14 118 12 [1,4,11,0,0,3,10,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step112378 : Forces 14 118 13 [1,4,0,11,0,3,10,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step112379 : Forces 14 118 13 [1,4,12,11,0,3,10,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112380 : Forces 14 118 13 [1,4,0,11,12,3,10,0,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112381 : Forces 14 118 13 [1,4,0,11,0,3,10,12,6,0,8,7,2] [] Required := by
  refine priced 4999 [(64,p 0xd9aa48c520528e294626414834618830c2),(513,p 0x365a9229481e394824418820c2),(192,p 0x1729491e314824418820c2)] ?_
  decide +kernel

theorem step112382 : Forces 14 118 13 [1,4,0,11,0,3,10,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step65554 : Forces 14 118 12 [1,4,0,11,0,3,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step112378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112379⟩, True.intro⟩, step112380⟩, True.intro⟩, True.intro⟩, step112381⟩, True.intro⟩, step112382⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112383 : Forces 14 118 13 [1,4,0,0,11,3,10,0,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step112384 : Forces 14 118 13 [1,4,12,0,11,3,10,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112385 : Forces 14 118 13 [1,4,0,12,11,3,10,0,6,0,8,7,2] [] Required := by
  refine priced 10000 [(465,p 0xd9aa4972907148309414420834618830c2),(233,p 0x6cd524b9283894184a0a34618830c2),(232,p 0x366a9254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step112386 : Forces 14 118 13 [1,4,0,0,11,3,10,12,6,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step112387 : Forces 14 118 13 [1,4,0,0,11,3,10,0,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step65555 : Forces 14 118 12 [1,4,0,0,11,3,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step112383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112384⟩, step112385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step112386⟩, True.intro⟩, step112387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65556 : Forces 14 118 12 [1,4,0,0,0,3,10,11,6,0,8,7,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step65557 : Forces 14 118 12 [1,4,0,0,0,3,10,0,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34344 : Forces 14 118 11 [1,4,0,0,0,3,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step65552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65553⟩, step65554⟩, step65555⟩, True.intro⟩, True.intro⟩, step65556⟩, True.intro⟩, step65557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65558 : Forces 14 118 12 [1,4,0,0,0,3,0,10,6,0,8,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step65559 : Forces 14 118 12 [1,4,11,0,0,3,0,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step112388 : Forces 14 118 13 [1,4,0,11,0,3,0,10,6,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step112389 : Forces 14 118 13 [1,4,12,11,0,3,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step112390 : Forces 14 118 13 [1,4,0,11,12,3,0,10,6,0,8,7,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step112391 : Forces 14 118 13 [1,4,0,11,0,3,12,10,6,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step112392 : Forces 14 118 13 [1,4,0,11,0,3,0,10,6,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step65560 : Forces 14 118 12 [1,4,0,11,0,3,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step112388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112389⟩, True.intro⟩, step112390⟩, True.intro⟩, step112391⟩, True.intro⟩, True.intro⟩, step112392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65561 : Forces 14 118 12 [1,4,0,0,11,3,0,10,6,0,8,7,2] [] Required := by
  refine priced 10004 [(667,p 0x1b35491aa41528e612729134618830c2),(666,p 0xa52878e73091c318818c2)] ?_
  decide +kernel

theorem step65562 : Forces 14 118 12 [1,4,0,0,0,3,11,10,6,0,8,7,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35491aa40b51c5a8c4d33c618830c2),(556,p 0x6cb52452903cd24418820c2),(778,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step65563 : Forces 14 118 12 [1,4,0,0,0,3,0,10,6,11,8,7,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step34345 : Forces 14 118 11 [1,4,0,0,0,3,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step65558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65559⟩, step65560⟩, step65561⟩, True.intro⟩, step65562⟩, True.intro⟩, True.intro⟩, step65563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34346 : Forces 14 118 11 [1,4,0,0,0,3,0,0,6,10,8,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step18251 : Forces 14 118 10 [1,4,0,0,0,3,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step34340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34341⟩, step34342⟩, step34343⟩, True.intro⟩, step34344⟩, step34345⟩, True.intro⟩, step34346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9074 : Forces 14 118 9 [1,4,0,0,0,3,0,0,6,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step18251
  decide +kernel

theorem step3786 : Forces 14 118 8 [1,4,0,0,0,3,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step9067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9068⟩, step9069⟩, step9070⟩, True.intro⟩, step9071⟩, step9072⟩, True.intro⟩, step9073⟩, step9074⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
