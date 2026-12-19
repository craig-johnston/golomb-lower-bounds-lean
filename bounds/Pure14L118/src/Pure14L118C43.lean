import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12605 : Forces 14 118 10 [1,5,0,0,0,2,0,0,8,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23614 : Forces 14 118 11 [1,5,9,0,0,2,0,0,8,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step23615 : Forces 14 118 11 [1,5,9,10,0,2,0,0,8,0,0,4,3] [] Required := by
  refine priced 10001 [(417,p 0x6db35492ea9473111ca40c51862883142),(416,p 0x1b6cc524aa649cc3c62903146),(834,p 0x36a94a493447398314a)] ?_
  decide +kernel

theorem step23616 : Forces 14 118 11 [1,5,9,0,10,2,0,0,8,0,0,4,3] [] Required := by
  refine priced 9998 [(187,p 0x6db354936a94730939478e41862083102),(280,p 0x6db35492ea94730939478e41862083102),(187,p 0x6db35492e992730939478c41862083102),(1028,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step44290 : Forces 14 118 12 [1,5,9,0,0,2,10,0,8,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step44291 : Forces 14 118 12 [1,5,9,11,0,2,10,0,8,0,0,4,3] [] Required := by
  refine priced 10006 [(556,p 0x36d9aa49529071483111ca40e51862883142),(555,p 0x1b54a5249908388418314a),(556,p 0x36a94a488420314a),(1666,p 0x5ca5284210)] ?_
  decide +kernel

theorem step44292 : Forces 14 118 12 [1,5,9,0,11,2,10,0,8,0,0,4,3] [] Required := by
  refine priced 9999 [(645,p 0x36d9aa495290712830941478e41862083102),(323,p 0xdaa52924c841c2908),(322,p 0x36a94a4884202108),(2258,p 0x5ca5284210)] ?_
  decide +kernel

theorem step44293 : Forces 14 118 12 [1,5,9,0,0,2,10,11,8,0,0,4,3] [] Required := by
  refine priced 33 [(2,p 0xdb6529229482268841842082102),(1,p 0xdb6529229481e68841842082102),(2,p 0xdb2529229481e68841842082102),(1,p 0x6d529491a2108),(1,p 0x5d529491a2108),(1,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step44294 : Forces 14 118 12 [1,5,9,0,0,2,10,0,8,11,0,4,3] [] Required := by
  refine priced 10000 [(460,p 0x366ad435692e520e29062278c41862083102),(574,p 0x366ad42d692a4a0e25061e68841842082102),(230,p 0x6ad625081a2108),(115,p 0x62d625081a2108),(230,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step44295 : Forces 14 118 12 [1,5,9,0,0,2,10,0,8,0,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23617 : Forces 14 118 11 [1,5,9,0,0,2,10,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step44290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44291⟩, step44292⟩, True.intro⟩, True.intro⟩, step44293⟩, True.intro⟩, step44294⟩, step44295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23618 : Forces 14 118 11 [1,5,9,0,0,2,0,10,8,0,0,4,3] [] Required := by
  refine priced 10002 [(488,p 0x6db354918a41528e62678c41862083102),(244,p 0x6db2d4914a41324e61e68841842082102),(122,p 0x36a94a49120e61a48841842082102),(244,p 0xdaa52924473986922106),(609,p 0xdaa52923c73986922106)] ?_
  decide +kernel

theorem step23619 : Forces 14 118 11 [1,5,9,0,0,2,0,0,8,10,0,4,3] [] Required := by
  refine priced 10003 [(455,p 0x6cd5a86ad25d528e62278c41862083102),(454,p 0x6cd5a85ad255324e61e68841842082102),(455,p 0x1ab5933c73986922106),(454,p 0x62d64cf1ce61a2108)] ?_
  decide +kernel

theorem step23620 : Forces 14 118 11 [1,5,9,0,0,2,0,0,8,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12606 : Forces 14 118 10 [1,5,9,0,0,2,0,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step23614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23615⟩, step23616⟩, True.intro⟩, step23617⟩, step23618⟩, True.intro⟩, step23619⟩, step23620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23621 : Forces 14 118 11 [1,5,0,9,0,2,0,0,8,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step23622 : Forces 14 118 11 [1,5,10,9,0,2,0,0,8,0,0,4,3] [] Required := by
  refine priced 10001 [(417,p 0x6db35492ea9473111ca40c51862883142),(416,p 0x1b6cc524aa649cc3c62903146),(834,p 0x36a94a493447398314a)] ?_
  decide +kernel

theorem step23623 : Forces 14 118 11 [1,5,0,9,10,2,0,0,8,0,0,4,3] [] Required := by
  refine priced 10004 [(93,p 0x6db35492ea94730939449c83c618830c2),(187,p 0x6db35492ea92730939441c834618830c2),(468,p 0x6db35492ea92730839439c834518828c2),(187,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step23624 : Forces 14 118 11 [1,5,0,9,0,2,10,0,8,0,0,4,3] [] Required := by
  refine priced 10002 [(278,p 0x6db35492e520e250622394834618830c2),(833,p 0x6db2d492a4a0e25061e394824418820c2),(278,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step44296 : Forces 14 118 12 [1,5,0,9,0,2,0,10,8,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44297 : Forces 14 118 12 [1,5,11,9,0,2,0,10,8,0,0,4,3] [] Required := by
  refine priced 10000 [(294,p 0x36d9aa48d520a9473131ca40c51862883142),(588,p 0xdb65a9229482649cc3c62902946),(589,p 0x36b94a49120e61a3148)] ?_
  decide +kernel

theorem step44298 : Forces 14 118 12 [1,5,0,9,11,2,0,10,8,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step44299 : Forces 14 118 12 [1,5,0,9,0,2,11,10,8,0,0,4,3] [] Required := by
  refine priced 10006 [(179,p 0x36d9aa48b520528e29462641483c618830c2),(535,p 0xdb6629229481e394824418820c2),(357,p 0xdb65a9229481e394824418820c2),(358,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step44300 : Forces 14 118 12 [1,5,0,9,0,2,0,10,8,11,0,4,3] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step44301 : Forces 14 118 12 [1,5,0,9,0,2,0,10,8,0,11,4,3] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step23625 : Forces 14 118 11 [1,5,0,9,0,2,0,10,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step44296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44297⟩, True.intro⟩, step44298⟩, True.intro⟩, step44299⟩, True.intro⟩, True.intro⟩, step44300⟩, step44301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23626 : Forces 14 118 11 [1,5,0,9,0,2,0,0,8,10,0,4,3] [] Required := by
  refine priced 10004 [(108,p 0x6cd5a86ad26d528e626414834618830c2),(161,p 0x6cd5a86ad25d528e622414834618830c2),(161,p 0x6cd5a86ad25d524e622394834618830c2),(645,p 0x6cd5a85ad255320e61e314824418820c2),(162,p 0x366ad455320e61e314824418820c2)] ?_
  decide +kernel

theorem step44302 : Forces 14 118 12 [1,5,0,9,0,2,0,0,8,0,10,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44303 : Forces 14 118 12 [1,5,11,9,0,2,0,0,8,0,10,4,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step44304 : Forces 14 118 12 [1,5,0,9,11,2,0,0,8,0,10,4,3] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step44305 : Forces 14 118 12 [1,5,0,9,0,2,11,0,8,0,10,4,3] [] Required := by
  refine priced 10000 [(385,p 0x1b35492a4a0e250622394834418820c2),(769,p 0x1b2d492a4a0e25061e394824418820c2),(384,p 0x17294926420e21061e314824418820c2)] ?_
  decide +kernel

theorem step83186 : Forces 14 118 13 [1,5,0,9,0,2,0,11,8,0,10,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83187 : Forces 14 118 13 [1,5,12,9,0,2,0,11,8,0,10,4,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step83188 : Forces 14 118 13 [1,5,0,9,12,2,0,11,8,0,10,4,3] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step83189 : Forces 14 118 13 [1,5,0,9,0,2,12,11,8,0,10,4,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step83190 : Forces 14 118 13 [1,5,0,9,0,2,0,11,8,12,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44306 : Forces 14 118 12 [1,5,0,9,0,2,0,11,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step83186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83187⟩, True.intro⟩, step83188⟩, True.intro⟩, step83189⟩, True.intro⟩, True.intro⟩, step83190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44307 : Forces 14 118 12 [1,5,0,9,0,2,0,0,8,11,10,4,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23627 : Forces 14 118 11 [1,5,0,9,0,2,0,0,8,0,10,4,3] [] Required := by
  refine splitGap ?_ step44302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44303⟩, True.intro⟩, step44304⟩, True.intro⟩, step44305⟩, step44306⟩, True.intro⟩, step44307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12607 : Forces 14 118 10 [1,5,0,9,0,2,0,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step23621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23622⟩, True.intro⟩, step23623⟩, True.intro⟩, step23624⟩, step23625⟩, True.intro⟩, step23626⟩, step23627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12608 : Forces 14 118 10 [1,5,0,0,9,2,0,0,8,0,0,4,3] [] Required := by
  refine priced 9998 [(714,p 0xdb66a925d528e612728f34618830c2),(357,p 0x6d729492678e73091c318818c2),(358,p 0x3652944cf1ce61218c6)] ?_
  decide +kernel

theorem step23628 : Forces 14 118 11 [1,5,0,0,0,2,9,0,8,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step83191 : Forces 14 118 13 [1,5,10,0,0,2,9,0,8,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step83192 : Forces 14 118 13 [1,5,10,12,0,2,9,0,8,0,0,4,3] [] Required := by
  refine priced 4998 [(128,p 0x36d9aa49529071483111ca40e51862883142),(577,p 0x6db2949264a0e25061e3148),(64,p 0x6db294926420e21061e3148)] ?_
  decide +kernel

theorem step83193 : Forces 14 118 13 [1,5,10,0,12,2,9,0,8,0,0,4,3] [] Required := by
  refine priced 33 [(2,p 0x36d9aa495290714830941478e41862083102),(2,p 0xdaa52924c841c2108),(1,p 0x3652944c841c2108),(2,p 0xd94a5084202108)] ?_
  decide +kernel

theorem step83194 : Forces 14 118 13 [1,5,10,0,0,2,9,12,8,0,0,4,3] [] Required := by
  refine priced 10002 [(152,p 0x1b6cb524529029471e58841842082102),(1515,p 0xdae529229481e58841842082102),(606,p 0x6d529491a2108),(454,p 0x5d529491a2108),(606,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step83195 : Forces 14 118 13 [1,5,10,0,0,2,9,0,8,12,0,4,3] [] Required := by
  refine priced 10000 [(227,p 0x366ad435692e520e29062678e41862083102),(114,p 0x366ad435692a520e29062278c41862083102),(795,p 0x366ad42d692a4a0e25061e68841842082102),(569,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step83196 : Forces 14 118 13 [1,5,10,0,0,2,9,0,8,0,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44308 : Forces 14 118 12 [1,5,10,0,0,2,9,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step83191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83192⟩, step83193⟩, True.intro⟩, True.intro⟩, step83194⟩, True.intro⟩, step83195⟩, step83196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23629 : Forces 14 118 11 [1,5,10,0,0,2,9,0,8,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step44308
  decide +kernel

theorem step23630 : Forces 14 118 11 [1,5,0,10,0,2,9,0,8,0,0,4,3] [] Required := by
  refine priced 10002 [(278,p 0x6db35492e520e250622394834618830c2),(833,p 0x6db2d492a4a0e25061e394824418820c2),(278,p 0x6d92949264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23631 : Forces 14 118 11 [1,5,0,0,10,2,9,0,8,0,0,4,3] [] Required := by
  refine priced 10006 [(299,p 0x6db35492e520e290612828f3c618830c2),(597,p 0x6db35492a4a0e250610828f34418820c2),(298,p 0x36b94a49321071083091c318818c2),(149,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step23632 : Forces 14 118 11 [1,5,0,0,0,2,9,10,8,0,0,4,3] [] Required := by
  refine priced 10002 [(143,p 0x6db35491aa40b51c528c4d33c618830c2),(143,p 0x6db354916a40a51c528c4cf2c518828c2),(785,p 0x1b6ca52452903cd24418820c2),(72,p 0x1b5ca52452903cd24418820c2),(571,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step23633 : Forces 14 118 11 [1,5,0,0,0,2,9,0,8,10,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(527,p 0x6cd5a86ad254941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step23634 : Forces 14 118 11 [1,5,0,0,0,2,9,0,8,0,10,4,3] [] Required := by
  refine priced 10004 [(132,p 0x366a9254941c4a0c44f34618830c2),(657,p 0x36629254941c4a0c44f24418820c2),(527,p 0x365a924c941c4a0c3cd24418820c2),(395,p 0xa52842103491c318818c2),(131,p 0x842069218c6)] ?_
  decide +kernel

theorem step12609 : Forces 14 118 10 [1,5,0,0,0,2,9,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step23628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23629⟩, step23630⟩, step23631⟩, True.intro⟩, True.intro⟩, step23632⟩, True.intro⟩, step23633⟩, step23634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23635 : Forces 14 118 11 [1,5,0,0,0,2,0,9,8,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step44309 : Forces 14 118 12 [1,5,10,0,0,2,0,9,8,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step83197 : Forces 14 118 13 [1,5,10,11,0,2,0,9,8,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a9273111ca40c51852882942),(2,p 0x6db294914a41320e61e3148),(2,p 0x365294447398314a)] ?_
  decide +kernel

theorem step83198 : Forces 14 118 13 [1,5,10,11,12,2,0,9,8,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step83199 : Forces 14 118 13 [1,5,10,11,0,2,12,9,8,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step83200 : Forces 14 118 13 [1,5,10,11,0,2,0,9,8,12,0,4,3] [] Required := by
  refine priced 10003 [(185,p 0x1b356a1ab48d5a0a94731320a40c51862883142),(371,p 0x1b356a1ab48d5a0a9473111ca40c51862883142),(370,p 0x1b356a16b49324e61e3148),(185,p 0xd96b51320e61a2948)] ?_
  decide +kernel

theorem step83201 : Forces 14 118 13 [1,5,10,11,0,2,0,9,8,0,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44310 : Forces 14 118 12 [1,5,10,11,0,2,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step83197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83198⟩, True.intro⟩, step83199⟩, True.intro⟩, True.intro⟩, step83200⟩, step83201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44311 : Forces 14 118 12 [1,5,10,0,11,2,0,9,8,0,0,4,3] [] Required := by
  refine priced 9998 [(571,p 0x36d9aa48d520a94730939478c41862083102),(143,p 0x36d96a48a520992730839478c41862083102),(286,p 0xdaa52924473982108),(143,p 0x3652944473982108),(286,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step44312 : Forces 14 118 12 [1,5,10,0,0,2,11,9,8,0,0,4,3] [] Required := by
  refine priced 33 [(2,p 0xdb6529229482268841842082102),(1,p 0xdb6529229481e68841842082102),(2,p 0xdb2529229481e68841842082102),(1,p 0x6d529491a2108),(1,p 0x5d529491a2108),(1,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step44313 : Forces 14 118 12 [1,5,10,0,0,2,0,9,8,11,0,4,3] [] Required := by
  refine priced 102 [(5,p 0x366ad435691ab41528e62678c41862083102),(3,p 0x1b356a16b49324e61e68841842082102),(3,p 0xd9ab51320e61e68841842082102),(1,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step44314 : Forces 14 118 12 [1,5,10,0,0,2,0,9,8,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23636 : Forces 14 118 11 [1,5,10,0,0,2,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step44309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44310⟩, step44311⟩, True.intro⟩, step44312⟩, True.intro⟩, True.intro⟩, step44313⟩, step44314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44315 : Forces 14 118 12 [1,5,0,10,0,2,0,9,8,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step44316 : Forces 14 118 12 [1,5,11,10,0,2,0,9,8,0,0,4,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step44317 : Forces 14 118 12 [1,5,0,10,11,2,0,9,8,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x36d9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step44318 : Forces 14 118 12 [1,5,0,10,0,2,11,9,8,0,0,4,3] [] Required := by
  refine priced 10006 [(179,p 0x36d9aa48b520528e29462641483c618830c2),(535,p 0xdb6629229481e394824418820c2),(357,p 0xdb65a9229481e394824418820c2),(358,p 0x6d729491e314824418820c2)] ?_
  decide +kernel

theorem step44319 : Forces 14 118 12 [1,5,0,10,0,2,0,9,8,11,0,4,3] [] Required := by
  refine priced 10003 [(380,p 0x366ad435691ab41528e626414834618830c2),(126,p 0x1b356a16b49320e61e314824418820c2),(633,p 0xd9ab51320e61e314824418820c2),(127,p 0xd9ab51120e61a314824418820c2)] ?_
  decide +kernel

theorem step83202 : Forces 14 118 13 [1,5,0,10,0,2,0,9,8,0,11,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83203 : Forces 14 118 13 [1,5,12,10,0,2,0,9,8,0,11,4,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step83204 : Forces 14 118 13 [1,5,0,10,12,2,0,9,8,0,11,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83205 : Forces 14 118 13 [1,5,0,10,0,2,12,9,8,0,11,4,3] [] Required := by
  refine priced 10002 [(357,p 0xd9aa48c520528e294626414834618830c2),(833,p 0x325a9229481e314824418820c2),(120,p 0x1729491a314824418820c2)] ?_
  decide +kernel

theorem step83206 : Forces 14 118 13 [1,5,0,10,0,2,0,9,8,12,11,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44320 : Forces 14 118 12 [1,5,0,10,0,2,0,9,8,0,11,4,3] [] Required := by
  refine splitGap ?_ step83202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83203⟩, True.intro⟩, step83204⟩, True.intro⟩, step83205⟩, True.intro⟩, True.intro⟩, step83206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23637 : Forces 14 118 11 [1,5,0,10,0,2,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step44315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44316⟩, True.intro⟩, step44317⟩, True.intro⟩, step44318⟩, True.intro⟩, True.intro⟩, step44319⟩, step44320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23638 : Forces 14 118 11 [1,5,0,0,10,2,0,9,8,0,0,4,3] [] Required := by
  refine priced 10003 [(235,p 0x6db35491aa41528e612729134618830c2),(236,p 0x6db354918a41528e612729134618830c2),(235,p 0x6db354918a41524e612728d34618830c2),(78,p 0x36c94a48a52088e730b1c318818c2),(432,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step23639 : Forces 14 118 11 [1,5,0,0,0,2,10,9,8,0,0,4,3] [] Required := by
  refine priced 10002 [(143,p 0x6db35491aa40b51c528c4d33c618830c2),(143,p 0x6db354916a40a51c528c4cf2c518828c2),(785,p 0x1b6ca52452903cd24418820c2),(72,p 0x1b5ca52452903cd24418820c2),(571,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step23640 : Forces 14 118 11 [1,5,0,0,0,2,0,9,8,10,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a86ad235682a51cc4d134618830c2),(1,p 0x6cd5a86ad22d682649cc3cd24418820c2),(1,p 0x1b356a2649cc3cd24418820c2)] ?_
  decide +kernel

theorem step23641 : Forces 14 118 11 [1,5,0,0,0,2,0,9,8,0,10,4,3] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step12610 : Forces 14 118 10 [1,5,0,0,0,2,0,9,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step23635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23636⟩, step23637⟩, step23638⟩, True.intro⟩, step23639⟩, True.intro⟩, True.intro⟩, step23640⟩, step23641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12611 : Forces 14 118 10 [1,5,0,0,0,2,0,0,8,9,0,4,3] [] Required := by
  refine priced 42 [(2,p 0xd9ab50d5a4caa51cc44f34618830c2),(1,p 0xd9ab50d5a4aaa51cc44f34418820c2),(1,p 0xd9ab50d5a4aa649cc3cd24418820c2),(1,p 0xc5ac89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step23642 : Forces 14 118 11 [1,5,0,0,0,2,0,0,8,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23643 : Forces 14 118 11 [1,5,10,0,0,2,0,0,8,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step44321 : Forces 14 118 12 [1,5,0,10,0,2,0,0,8,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step44322 : Forces 14 118 12 [1,5,11,10,0,2,0,0,8,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44323 : Forces 14 118 12 [1,5,0,10,11,2,0,0,8,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44324 : Forces 14 118 12 [1,5,0,10,0,2,11,0,8,0,9,4,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step83207 : Forces 14 118 13 [1,5,0,10,0,2,0,11,8,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83208 : Forces 14 118 13 [1,5,12,10,0,2,0,11,8,0,9,4,3] [] Required := by
  refine priced 4 [(1,p 0xc94a49120e61a3148)] ?_
  decide +kernel

theorem step83209 : Forces 14 118 13 [1,5,0,10,12,2,0,11,8,0,9,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83210 : Forces 14 118 13 [1,5,0,10,0,2,12,11,8,0,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83211 : Forces 14 118 13 [1,5,0,10,0,2,0,11,8,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44325 : Forces 14 118 12 [1,5,0,10,0,2,0,11,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step83207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83208⟩, True.intro⟩, step83209⟩, True.intro⟩, step83210⟩, True.intro⟩, True.intro⟩, step83211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44326 : Forces 14 118 12 [1,5,0,10,0,2,0,0,8,11,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23644 : Forces 14 118 11 [1,5,0,10,0,2,0,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step44321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44322⟩, True.intro⟩, step44323⟩, True.intro⟩, step44324⟩, step44325⟩, True.intro⟩, step44326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23645 : Forces 14 118 11 [1,5,0,0,10,2,0,0,8,0,9,4,3] [] Required := by
  refine priced 10001 [(522,p 0x366a926d528e612729134618830c2),(75,p 0x366a925d324e610728f34618830c2),(224,p 0x1929492678e730d1c318818c2),(560,p 0x294a2278e73091c318818c2),(485,p 0x529444f1ce61218c6)] ?_
  decide +kernel

theorem step23646 : Forces 14 118 11 [1,5,0,0,0,2,10,0,8,0,9,4,3] [] Required := by
  refine priced 10004 [(132,p 0x366a9254941c4a0c44f34618830c2),(657,p 0x36629254941c4a0c44f24418820c2),(527,p 0x365a924c941c4a0c3cd24418820c2),(395,p 0xa52842103491c318818c2),(131,p 0x842069218c6)] ?_
  decide +kernel

theorem step44327 : Forces 14 118 12 [1,5,0,0,0,2,0,10,8,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step44328 : Forces 14 118 12 [1,5,11,0,0,2,0,10,8,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step83212 : Forces 14 118 13 [1,5,0,11,0,2,0,10,8,0,9,4,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step83213 : Forces 14 118 13 [1,5,12,11,0,2,0,10,8,0,9,4,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step83214 : Forces 14 118 13 [1,5,0,11,12,2,0,10,8,0,9,4,3] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step83215 : Forces 14 118 13 [1,5,0,11,0,2,12,10,8,0,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b2d491e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83216 : Forces 14 118 13 [1,5,0,11,0,2,0,10,8,12,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step44329 : Forces 14 118 12 [1,5,0,11,0,2,0,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step83212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83213⟩, True.intro⟩, step83214⟩, True.intro⟩, step83215⟩, True.intro⟩, True.intro⟩, step83216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44330 : Forces 14 118 12 [1,5,0,0,11,2,0,10,8,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44331 : Forces 14 118 12 [1,5,0,0,0,2,11,10,8,0,9,4,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step44332 : Forces 14 118 12 [1,5,0,0,0,2,0,10,8,11,9,4,3] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step23647 : Forces 14 118 11 [1,5,0,0,0,2,0,10,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step44327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44328⟩, step44329⟩, step44330⟩, True.intro⟩, step44331⟩, True.intro⟩, True.intro⟩, step44332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23648 : Forces 14 118 11 [1,5,0,0,0,2,0,0,8,10,9,4,3] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12612 : Forces 14 118 10 [1,5,0,0,0,2,0,0,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step23642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23643⟩, step23644⟩, step23645⟩, True.intro⟩, step23646⟩, step23647⟩, True.intro⟩, step23648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5942 : Forces 14 118 9 [1,5,0,0,0,2,0,0,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step12605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12606⟩, step12607⟩, step12608⟩, True.intro⟩, step12609⟩, step12610⟩, True.intro⟩, step12611⟩, step12612⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
