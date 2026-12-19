import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37592 : Forces 13 101 9 [1,0,0,0,0,3,0,5,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step139531 : Forces 13 101 11 [1,8,0,0,0,3,0,5,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step216711 : Forces 13 101 12 [1,8,10,0,0,3,0,5,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step381297 : Forces 13 101 14 [1,8,10,11,0,3,0,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step420617 : Forces 13 101 15 [1,8,10,11,13,3,0,5,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420618 : Forces 13 101 15 [1,8,10,11,13,3,14,5,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420619 : Forces 13 101 15 [1,8,10,11,13,3,0,5,7,14,4,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step381298 : Forces 13 101 14 [1,8,10,11,13,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step420617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420618⟩, True.intro⟩, True.intro⟩, step420619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381299 : Forces 13 101 14 [1,8,10,11,0,3,13,5,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step381300 : Forces 13 101 14 [1,8,10,11,0,3,0,5,7,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309534 : Forces 13 101 13 [1,8,10,11,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step381297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381298⟩, True.intro⟩, step381299⟩, True.intro⟩, True.intro⟩, step381300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216712 : Forces 13 101 12 [1,8,10,11,0,3,0,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309534
  decide +kernel

theorem step381301 : Forces 13 101 14 [1,8,10,0,11,3,0,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439499 : Forces 13 101 16 [1,8,10,13,11,3,0,5,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439500 : Forces 13 101 16 [1,8,10,13,11,3,15,5,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step439501 : Forces 13 101 16 [1,8,10,13,11,3,0,5,7,15,4,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step420620 : Forces 13 101 15 [1,8,10,13,11,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step439499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439500⟩, True.intro⟩, True.intro⟩, step439501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381302 : Forces 13 101 14 [1,8,10,13,11,3,0,5,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420620
  decide +kernel

theorem step381303 : Forces 13 101 14 [1,8,10,0,11,3,13,5,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step381304 : Forces 13 101 14 [1,8,10,0,11,3,0,5,7,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step309535 : Forces 13 101 13 [1,8,10,0,11,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step381301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step381302⟩, True.intro⟩, True.intro⟩, step381303⟩, True.intro⟩, True.intro⟩, step381304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216713 : Forces 13 101 12 [1,8,10,0,11,3,0,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309535
  decide +kernel

theorem step216714 : Forces 13 101 12 [1,8,10,0,0,3,11,5,7,0,4,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step216715 : Forces 13 101 12 [1,8,10,0,0,3,0,5,7,11,4,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step139532 : Forces 13 101 11 [1,8,10,0,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step216711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216712⟩, step216713⟩, True.intro⟩, step216714⟩, True.intro⟩, True.intro⟩, step216715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216716 : Forces 13 101 12 [1,8,0,10,0,3,0,5,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step381305 : Forces 13 101 14 [1,8,11,10,0,3,0,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step420621 : Forces 13 101 15 [1,8,11,10,13,3,0,5,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step420622 : Forces 13 101 15 [1,8,11,10,13,3,14,5,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step420623 : Forces 13 101 15 [1,8,11,10,13,3,0,5,7,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381306 : Forces 13 101 14 [1,8,11,10,13,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step420621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420622⟩, True.intro⟩, True.intro⟩, step420623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381307 : Forces 13 101 14 [1,8,11,10,0,3,13,5,7,0,4,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step381308 : Forces 13 101 14 [1,8,11,10,0,3,0,5,7,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step309536 : Forces 13 101 13 [1,8,11,10,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step381305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381306⟩, True.intro⟩, step381307⟩, True.intro⟩, True.intro⟩, step381308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216717 : Forces 13 101 12 [1,8,11,10,0,3,0,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309536
  decide +kernel

theorem step216718 : Forces 13 101 12 [1,8,0,10,11,3,0,5,7,0,4,2] [] Required := by
  refine priced 84 [(1,p 0xc98a48c520b94730939441c834618830c2),(2,p 0xc98a48c520992730939441c834618830c2),(6,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step216719 : Forces 13 101 12 [1,8,0,10,0,3,11,5,7,0,4,2] [] Required := by
  refine priced 10001 [(417,p 0xc98a48c520628e31462649483c618830c2),(416,p 0x32629231482231482c418820c2)] ?_
  decide +kernel

theorem step216720 : Forces 13 101 12 [1,8,0,10,0,3,0,5,7,11,4,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step139533 : Forces 13 101 11 [1,8,0,10,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step216716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216717⟩, True.intro⟩, step216718⟩, True.intro⟩, step216719⟩, True.intro⟩, True.intro⟩, step216720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216721 : Forces 13 101 12 [1,8,0,0,10,3,0,5,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step420624 : Forces 13 101 15 [1,8,11,0,10,3,0,5,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step439502 : Forces 13 101 16 [1,8,11,14,10,3,0,5,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step439503 : Forces 13 101 16 [1,8,11,14,10,3,15,5,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step439504 : Forces 13 101 16 [1,8,11,14,10,3,0,5,7,15,4,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step420625 : Forces 13 101 15 [1,8,11,14,10,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step439502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439503⟩, True.intro⟩, True.intro⟩, step439504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420626 : Forces 13 101 15 [1,8,11,0,10,3,14,5,7,0,4,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step420627 : Forces 13 101 15 [1,8,11,0,10,3,0,5,7,14,4,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step381309 : Forces 13 101 14 [1,8,11,0,10,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step420624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420625⟩, True.intro⟩, True.intro⟩, step420626⟩, True.intro⟩, True.intro⟩, step420627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309537 : Forces 13 101 13 [1,8,11,0,10,3,0,5,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381309
  decide +kernel

theorem step216722 : Forces 13 101 12 [1,8,11,0,10,3,0,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309537
  decide +kernel

theorem step216723 : Forces 13 101 12 [1,8,0,11,10,3,0,5,7,0,4,2] [] Required := by
  refine priced 84 [(1,p 0xc98a48c520b94730939441c834618830c2),(2,p 0xc98a48c520992730939441c834618830c2),(6,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step216724 : Forces 13 101 12 [1,8,0,0,10,3,11,5,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98a48c520628e314614a2933c618830c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step216725 : Forces 13 101 12 [1,8,0,0,10,3,0,5,7,11,4,2] [] Required := by
  refine priced 10000 [(1429,p 0x111ce60e728d24318818c2),(1428,p 0xf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step139534 : Forces 13 101 11 [1,8,0,0,10,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step216721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step216722⟩, step216723⟩, True.intro⟩, True.intro⟩, step216724⟩, True.intro⟩, True.intro⟩, step216725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139535 : Forces 13 101 11 [1,8,0,0,0,3,10,5,7,0,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x64c524629044d24418820c2),(1667,p 0x69218c6),(1666,p 0x1218c6)] ?_
  decide +kernel

theorem step139536 : Forces 13 101 11 [1,8,0,0,0,3,0,5,7,10,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step79148 : Forces 13 101 10 [1,8,0,0,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step139531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139532⟩, step139533⟩, step139534⟩, True.intro⟩, step139535⟩, True.intro⟩, True.intro⟩, step139536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37593 : Forces 13 101 9 [1,8,0,0,0,3,0,5,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step79148
  decide +kernel

theorem step79149 : Forces 13 101 10 [1,0,8,0,0,3,0,5,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step216726 : Forces 13 101 12 [1,9,8,0,0,3,0,5,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step381310 : Forces 13 101 14 [1,9,8,11,0,3,0,5,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step381311 : Forces 13 101 14 [1,9,8,11,13,3,0,5,7,0,4,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step381312 : Forces 13 101 14 [1,9,8,11,0,3,13,5,7,0,4,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step381313 : Forces 13 101 14 [1,9,8,11,0,3,0,5,7,13,4,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step309538 : Forces 13 101 13 [1,9,8,11,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step381310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381311⟩, True.intro⟩, step381312⟩, True.intro⟩, True.intro⟩, step381313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216727 : Forces 13 101 12 [1,9,8,11,0,3,0,5,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step309538
  decide +kernel

theorem step216728 : Forces 13 101 12 [1,9,8,0,11,3,0,5,7,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0xc98a48c520992730939478c41862083102),(667,p 0xc98a48c520992730939468c41842082102),(222,p 0xc98a48c520992730839468c41842082102)] ?_
  decide +kernel

theorem step216729 : Forces 13 101 12 [1,9,8,0,0,3,11,5,7,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x32629231482268a41842082102),(2,p 0xa5286922106)] ?_
  decide +kernel

theorem step216730 : Forces 13 101 12 [1,9,8,0,0,3,0,5,7,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step139537 : Forces 13 101 11 [1,9,8,0,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step216726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216727⟩, step216728⟩, True.intro⟩, step216729⟩, True.intro⟩, True.intro⟩, step216730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79150 : Forces 13 101 10 [1,9,8,0,0,3,0,5,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139537
  decide +kernel

theorem step79151 : Forces 13 101 10 [1,0,8,9,0,3,0,5,7,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e622314818a3122082),(1,p 0x19314914a41324e622314818a3122082)] ?_
  decide +kernel

theorem step79152 : Forces 13 101 10 [1,0,8,0,9,3,0,5,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step79153 : Forces 13 101 10 [1,0,8,0,0,3,9,5,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step79154 : Forces 13 101 10 [1,0,8,0,0,3,0,5,7,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step37594 : Forces 13 101 9 [1,0,8,0,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step79149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79150⟩, True.intro⟩, step79151⟩, step79152⟩, True.intro⟩, step79153⟩, True.intro⟩, True.intro⟩, step79154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37595 : Forces 13 101 9 [1,0,0,8,0,3,0,5,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step37596 : Forces 13 101 9 [1,0,0,0,8,3,0,5,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482649cc24e51e6922082),(1,p 0x294a1238a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step37597 : Forces 13 101 9 [1,0,0,0,0,3,8,5,7,0,4,2] [] Required := by
  refine priced 10000 [(161,p 0x326292314818a38c518aa689a3082),(1022,p 0x64c52479a4922082),(430,p 0xc52869638e1882),(269,p 0x69238a1082)] ?_
  decide +kernel

theorem step37598 : Forces 13 101 9 [1,0,0,0,0,3,0,5,7,8,4,2] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step16888 : Forces 13 101 8 [1,0,0,0,0,3,0,5,7,0,4,2] [] Required := by
  refine splitGap ?_ step37592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37593⟩, step37594⟩, step37595⟩, step37596⟩, True.intro⟩, step37597⟩, True.intro⟩, True.intro⟩, step37598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37599 : Forces 13 101 9 [1,0,0,0,0,3,0,5,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step139538 : Forces 13 101 11 [1,8,0,0,0,3,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step309539 : Forces 13 101 13 [1,8,10,0,0,3,0,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step420628 : Forces 13 101 15 [1,8,10,12,0,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step439505 : Forces 13 101 16 [1,8,10,12,14,3,0,5,0,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step439506 : Forces 13 101 16 [1,8,10,12,14,3,15,5,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step439507 : Forces 13 101 16 [1,8,10,12,14,3,0,5,15,7,4,2] [] Required := by
  refine collision 3 5 8 11 26 ?_
  decide +kernel

theorem step420629 : Forces 13 101 15 [1,8,10,12,14,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step439505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439506⟩, True.intro⟩, step439507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420630 : Forces 13 101 15 [1,8,10,12,0,3,14,5,0,7,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420631 : Forces 13 101 15 [1,8,10,12,0,3,0,5,14,7,4,2] [] Required := by
  refine collision 1 4 7 11 30 ?_
  decide +kernel

theorem step381314 : Forces 13 101 14 [1,8,10,12,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420629⟩, True.intro⟩, step420630⟩, True.intro⟩, step420631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309540 : Forces 13 101 13 [1,8,10,12,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381314
  decide +kernel

theorem step420632 : Forces 13 101 15 [1,8,10,0,12,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447270 : Forces 13 101 17 [1,8,10,14,12,3,0,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447271 : Forces 13 101 17 [1,8,10,14,12,3,16,5,0,7,4,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step447272 : Forces 13 101 17 [1,8,10,14,12,3,0,5,16,7,4,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step439508 : Forces 13 101 16 [1,8,10,14,12,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step447270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447271⟩, True.intro⟩, step447272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420633 : Forces 13 101 15 [1,8,10,14,12,3,0,5,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step439508
  decide +kernel

theorem step420634 : Forces 13 101 15 [1,8,10,0,12,3,14,5,0,7,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step420635 : Forces 13 101 15 [1,8,10,0,12,3,0,5,14,7,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step381315 : Forces 13 101 14 [1,8,10,0,12,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420633⟩, True.intro⟩, True.intro⟩, step420634⟩, True.intro⟩, step420635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309541 : Forces 13 101 13 [1,8,10,0,12,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381315
  decide +kernel

theorem step309542 : Forces 13 101 13 [1,8,10,0,0,3,12,5,0,7,4,2] [] Required := by
  refine priced 5 [(1,p 0x5494a06962106),(1,p 0x1325281a2108),(1,p 0x2108)] ?_
  decide +kernel

theorem step309543 : Forces 13 101 13 [1,8,10,0,0,3,0,5,12,7,4,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step216731 : Forces 13 101 12 [1,8,10,0,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step309539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309540⟩, step309541⟩, True.intro⟩, step309542⟩, True.intro⟩, step309543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139539 : Forces 13 101 11 [1,8,10,0,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step216731
  decide +kernel

theorem step309544 : Forces 13 101 13 [1,8,0,10,0,3,0,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step420636 : Forces 13 101 15 [1,8,12,10,0,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step439509 : Forces 13 101 16 [1,8,12,10,14,3,0,5,0,7,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step439510 : Forces 13 101 16 [1,8,12,10,14,3,15,5,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step439511 : Forces 13 101 16 [1,8,12,10,14,3,0,5,15,7,4,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step420637 : Forces 13 101 15 [1,8,12,10,14,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step439509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439510⟩, True.intro⟩, step439511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420638 : Forces 13 101 15 [1,8,12,10,0,3,14,5,0,7,4,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step420639 : Forces 13 101 15 [1,8,12,10,0,3,0,5,14,7,4,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step381316 : Forces 13 101 14 [1,8,12,10,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420637⟩, True.intro⟩, step420638⟩, True.intro⟩, step420639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309545 : Forces 13 101 13 [1,8,12,10,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381316
  decide +kernel

theorem step420640 : Forces 13 101 15 [1,8,0,10,12,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420641 : Forces 13 101 15 [1,8,14,10,12,3,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 3 5 22 ?_
  decide +kernel

theorem step420642 : Forces 13 101 15 [1,8,0,10,12,3,14,5,0,7,4,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step420643 : Forces 13 101 15 [1,8,0,10,12,3,0,5,14,7,4,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step381317 : Forces 13 101 14 [1,8,0,10,12,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420642⟩, True.intro⟩, step420643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309546 : Forces 13 101 13 [1,8,0,10,12,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381317
  decide +kernel

theorem step420644 : Forces 13 101 15 [1,8,0,10,0,3,12,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447273 : Forces 13 101 17 [1,8,14,10,0,3,12,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step450711 : Forces 13 101 19 [1,8,14,10,16,3,12,5,0,7,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450712 : Forces 13 101 19 [1,8,14,10,16,3,12,5,18,7,4,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step450024 : Forces 13 101 18 [1,8,14,10,16,3,12,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step450711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447274 : Forces 13 101 17 [1,8,14,10,16,3,12,5,0,7,4,2] [] Required := by
  refine advance 6 8 ?_ step450024
  decide +kernel

theorem step447275 : Forces 13 101 17 [1,8,14,10,0,3,12,5,16,7,4,2] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step439512 : Forces 13 101 16 [1,8,14,10,0,3,12,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step447273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420645 : Forces 13 101 15 [1,8,14,10,0,3,12,5,0,7,4,2] [] Required := by
  refine advance 5 7 ?_ step439512
  decide +kernel

theorem step420646 : Forces 13 101 15 [1,8,0,10,14,3,12,5,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step420647 : Forces 13 101 15 [1,8,0,10,0,3,12,5,14,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step381318 : Forces 13 101 14 [1,8,0,10,0,3,12,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420645⟩, True.intro⟩, step420646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309547 : Forces 13 101 13 [1,8,0,10,0,3,12,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381318
  decide +kernel

theorem step309548 : Forces 13 101 13 [1,8,0,10,0,3,0,5,12,7,4,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step216732 : Forces 13 101 12 [1,8,0,10,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step309544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309545⟩, True.intro⟩, step309546⟩, True.intro⟩, step309547⟩, True.intro⟩, step309548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139540 : Forces 13 101 11 [1,8,0,10,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step216732
  decide +kernel

theorem step139541 : Forces 13 101 11 [1,8,0,0,10,3,0,5,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139542 : Forces 13 101 11 [1,8,0,0,0,3,10,5,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139543 : Forces 13 101 11 [1,8,0,0,0,3,0,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step79155 : Forces 13 101 10 [1,8,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step139538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139539⟩, step139540⟩, step139541⟩, True.intro⟩, step139542⟩, True.intro⟩, step139543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37600 : Forces 13 101 9 [1,8,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step79155
  decide +kernel

theorem step79156 : Forces 13 101 10 [1,0,8,0,0,3,0,5,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step309549 : Forces 13 101 13 [1,9,8,0,0,3,0,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step420648 : Forces 13 101 15 [1,9,8,12,0,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420649 : Forces 13 101 15 [1,9,8,12,14,3,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step420650 : Forces 13 101 15 [1,9,8,12,0,3,14,5,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step420651 : Forces 13 101 15 [1,9,8,12,0,3,0,5,14,7,4,2] [] Required := by
  refine collision 0 4 7 11 30 ?_
  decide +kernel

theorem step381319 : Forces 13 101 14 [1,9,8,12,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420649⟩, True.intro⟩, step420650⟩, True.intro⟩, step420651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309550 : Forces 13 101 13 [1,9,8,12,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381319
  decide +kernel

theorem step420652 : Forces 13 101 15 [1,9,8,0,12,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step447276 : Forces 13 101 17 [1,9,8,14,12,3,0,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step447277 : Forces 13 101 17 [1,9,8,14,12,3,16,5,0,7,4,2] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step447278 : Forces 13 101 17 [1,9,8,14,12,3,0,5,16,7,4,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step439513 : Forces 13 101 16 [1,9,8,14,12,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step447276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447277⟩, True.intro⟩, step447278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420653 : Forces 13 101 15 [1,9,8,14,12,3,0,5,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step439513
  decide +kernel

theorem step420654 : Forces 13 101 15 [1,9,8,0,12,3,14,5,0,7,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step420655 : Forces 13 101 15 [1,9,8,0,12,3,0,5,14,7,4,2] [] Required := by
  refine priced 6 [(1,p 0x990730739468841842082102)] ?_
  decide +kernel

theorem step381320 : Forces 13 101 14 [1,9,8,0,12,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420653⟩, True.intro⟩, True.intro⟩, step420654⟩, True.intro⟩, step420655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309551 : Forces 13 101 13 [1,9,8,0,12,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381320
  decide +kernel

theorem step309552 : Forces 13 101 13 [1,9,8,0,0,3,12,5,0,7,4,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step309553 : Forces 13 101 13 [1,9,8,0,0,3,0,5,12,7,4,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step216733 : Forces 13 101 12 [1,9,8,0,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step309549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309550⟩, step309551⟩, True.intro⟩, step309552⟩, True.intro⟩, step309553⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139544 : Forces 13 101 11 [1,9,8,0,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step216733
  decide +kernel

theorem step79157 : Forces 13 101 10 [1,9,8,0,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step139544
  decide +kernel

theorem step139545 : Forces 13 101 11 [1,0,8,9,0,3,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step139546 : Forces 13 101 11 [1,10,8,9,0,3,0,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step139547 : Forces 13 101 11 [1,0,8,9,10,3,0,5,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139548 : Forces 13 101 11 [1,0,8,9,0,3,10,5,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139549 : Forces 13 101 11 [1,0,8,9,0,3,0,5,10,7,4,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step79158 : Forces 13 101 10 [1,0,8,9,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step139545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139546⟩, True.intro⟩, True.intro⟩, step139547⟩, True.intro⟩, step139548⟩, True.intro⟩, step139549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139550 : Forces 13 101 11 [1,0,8,0,9,3,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step139551 : Forces 13 101 11 [1,10,8,0,9,3,0,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step139552 : Forces 13 101 11 [1,0,8,10,9,3,0,5,0,7,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x32625044839841ca1ce4122082),(1111,p 0x12948f1ce60a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step139553 : Forces 13 101 11 [1,0,8,0,9,3,10,5,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139554 : Forces 13 101 11 [1,0,8,0,9,3,0,5,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step79159 : Forces 13 101 10 [1,0,8,0,9,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step139550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139551⟩, True.intro⟩, step139552⟩, True.intro⟩, True.intro⟩, step139553⟩, True.intro⟩, step139554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79160 : Forces 13 101 10 [1,0,8,0,0,3,9,5,0,7,4,2] [] Required := by
  refine priced 10002 [(152,p 0xc98940c49c624c55320831e3882),(252,p 0xc98940c49c624c4d120831a3082),(1263,p 0x264a5034910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step79161 : Forces 13 101 10 [1,0,8,0,0,3,0,5,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step37601 : Forces 13 101 9 [1,0,8,0,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step79156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79157⟩, True.intro⟩, step79158⟩, step79159⟩, True.intro⟩, step79160⟩, True.intro⟩, step79161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79162 : Forces 13 101 10 [1,0,0,8,0,3,0,5,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step309554 : Forces 13 101 13 [1,9,0,8,0,3,0,5,0,7,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step420656 : Forces 13 101 15 [1,9,12,8,0,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step420657 : Forces 13 101 15 [1,9,12,8,14,3,0,5,0,7,4,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step420658 : Forces 13 101 15 [1,9,12,8,0,3,14,5,0,7,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step420659 : Forces 13 101 15 [1,9,12,8,0,3,0,5,14,7,4,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step381321 : Forces 13 101 14 [1,9,12,8,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420657⟩, True.intro⟩, step420658⟩, True.intro⟩, step420659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309555 : Forces 13 101 13 [1,9,12,8,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381321
  decide +kernel

theorem step420660 : Forces 13 101 15 [1,9,0,8,12,3,0,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step420661 : Forces 13 101 15 [1,9,14,8,12,3,0,5,0,7,4,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step447279 : Forces 13 101 17 [1,9,0,8,12,3,14,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step447280 : Forces 13 101 17 [1,9,16,8,12,3,14,5,0,7,4,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step447281 : Forces 13 101 17 [1,9,0,8,12,3,14,5,16,7,4,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step439514 : Forces 13 101 16 [1,9,0,8,12,3,14,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step447279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420662 : Forces 13 101 15 [1,9,0,8,12,3,14,5,0,7,4,2] [] Required := by
  refine advance 4 6 ?_ step439514
  decide +kernel

theorem step420663 : Forces 13 101 15 [1,9,0,8,12,3,0,5,14,7,4,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step381322 : Forces 13 101 14 [1,9,0,8,12,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420662⟩, True.intro⟩, step420663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309556 : Forces 13 101 13 [1,9,0,8,12,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381322
  decide +kernel

theorem step420664 : Forces 13 101 15 [1,9,0,8,0,3,12,5,0,7,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447282 : Forces 13 101 17 [1,9,14,8,0,3,12,5,0,7,4,2] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step447283 : Forces 13 101 17 [1,9,14,8,16,3,12,5,0,7,4,2] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step447284 : Forces 13 101 17 [1,9,14,8,0,3,12,5,16,7,4,2] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step439515 : Forces 13 101 16 [1,9,14,8,0,3,12,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step447282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420665 : Forces 13 101 15 [1,9,14,8,0,3,12,5,0,7,4,2] [] Required := by
  refine advance 5 7 ?_ step439515
  decide +kernel

theorem step420666 : Forces 13 101 15 [1,9,0,8,14,3,12,5,0,7,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step420667 : Forces 13 101 15 [1,9,0,8,0,3,12,5,14,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step381323 : Forces 13 101 14 [1,9,0,8,0,3,12,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step420664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420665⟩, True.intro⟩, step420666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309557 : Forces 13 101 13 [1,9,0,8,0,3,12,5,0,7,4,2] [] Required := by
  refine advance 9 12 ?_ step381323
  decide +kernel

theorem step309558 : Forces 13 101 13 [1,9,0,8,0,3,0,5,12,7,4,2] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step216734 : Forces 13 101 12 [1,9,0,8,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step309554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step309555⟩, True.intro⟩, step309556⟩, True.intro⟩, step309557⟩, True.intro⟩, step309558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139555 : Forces 13 101 11 [1,9,0,8,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 9 11 ?_ step216734
  decide +kernel

theorem step79163 : Forces 13 101 10 [1,9,0,8,0,3,0,5,0,7,4,2] [] Required := by
  refine advance 0 2 ?_ step139555
  decide +kernel

theorem step139556 : Forces 13 101 11 [1,0,9,8,0,3,0,5,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step139557 : Forces 13 101 11 [1,10,9,8,0,3,0,5,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step139558 : Forces 13 101 11 [1,0,9,8,10,3,0,5,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139559 : Forces 13 101 11 [1,0,9,8,0,3,10,5,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139560 : Forces 13 101 11 [1,0,9,8,0,3,0,5,10,7,4,2] [] Required := by
  refine collision 2 4 8 10 17 ?_
  decide +kernel

theorem step79164 : Forces 13 101 10 [1,0,9,8,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step139556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139557⟩, True.intro⟩, True.intro⟩, step139558⟩, True.intro⟩, step139559⟩, True.intro⟩, step139560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79165 : Forces 13 101 10 [1,0,0,8,9,3,0,5,0,7,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98941324e61072883906922082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step79166 : Forces 13 101 10 [1,0,0,8,0,3,9,5,0,7,4,2] [] Required := by
  refine priced 16 [(1,p 0xc98940b49c524c4482906922082),(3,p 0x12948629448a1082),(2,p 0x38a1082)] ?_
  decide +kernel

theorem step79167 : Forces 13 101 10 [1,0,0,8,0,3,0,5,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step37602 : Forces 13 101 9 [1,0,0,8,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step79162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79163⟩, step79164⟩, True.intro⟩, step79165⟩, True.intro⟩, step79166⟩, True.intro⟩, step79167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37603 : Forces 13 101 9 [1,0,0,0,8,3,0,5,0,7,4,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37604 : Forces 13 101 9 [1,0,0,0,0,3,8,5,0,7,4,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step37605 : Forces 13 101 9 [1,0,0,0,0,3,0,5,8,7,4,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step16889 : Forces 13 101 8 [1,0,0,0,0,3,0,5,0,7,4,2] [] Required := by
  refine splitGap ?_ step37599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37600⟩, step37601⟩, step37602⟩, step37603⟩, True.intro⟩, step37604⟩, True.intro⟩, step37605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16890 : Forces 13 101 8 [1,0,0,0,0,3,0,0,5,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step79168 : Forces 13 101 10 [1,7,0,0,0,3,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step139561 : Forces 13 101 11 [1,7,9,0,0,3,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step216735 : Forces 13 101 12 [1,7,9,10,0,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216736 : Forces 13 101 12 [1,7,9,10,11,3,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step309559 : Forces 13 101 13 [1,7,9,10,0,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step309560 : Forces 13 101 13 [1,7,9,10,12,3,11,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step309561 : Forces 13 101 13 [1,7,9,10,0,3,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309562 : Forces 13 101 13 [1,7,9,10,0,3,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216737 : Forces 13 101 12 [1,7,9,10,0,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309560⟩, True.intro⟩, True.intro⟩, step309561⟩, True.intro⟩, step309562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216738 : Forces 13 101 12 [1,7,9,10,0,3,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step216739 : Forces 13 101 12 [1,7,9,10,0,3,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139562 : Forces 13 101 11 [1,7,9,10,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216736⟩, True.intro⟩, step216737⟩, step216738⟩, True.intro⟩, step216739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216740 : Forces 13 101 12 [1,7,9,0,10,3,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step216741 : Forces 13 101 12 [1,7,9,11,10,3,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step309563 : Forces 13 101 13 [1,7,9,0,10,3,11,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439516 : Forces 13 101 16 [1,7,9,12,10,3,11,0,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439517 : Forces 13 101 16 [1,7,9,12,10,3,11,15,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step439518 : Forces 13 101 16 [1,7,9,12,10,3,11,0,5,15,4,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step420668 : Forces 13 101 15 [1,7,9,12,10,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step439516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439517⟩, True.intro⟩, step439518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381324 : Forces 13 101 14 [1,7,9,12,10,3,11,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step420668
  decide +kernel

theorem step309564 : Forces 13 101 13 [1,7,9,12,10,3,11,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step381324
  decide +kernel

theorem step309565 : Forces 13 101 13 [1,7,9,0,10,3,11,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309566 : Forces 13 101 13 [1,7,9,0,10,3,11,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216742 : Forces 13 101 12 [1,7,9,0,10,3,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309565⟩, True.intro⟩, step309566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216743 : Forces 13 101 12 [1,7,9,0,10,3,0,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step216744 : Forces 13 101 12 [1,7,9,0,10,3,0,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139563 : Forces 13 101 11 [1,7,9,0,10,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216741⟩, True.intro⟩, True.intro⟩, step216742⟩, step216743⟩, True.intro⟩, step216744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216745 : Forces 13 101 12 [1,7,9,0,0,3,10,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step309567 : Forces 13 101 13 [1,7,9,11,0,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step420669 : Forces 13 101 15 [1,7,9,11,12,3,10,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step420670 : Forces 13 101 15 [1,7,9,11,12,3,10,14,5,0,4,2] [] Required := by
  refine collision 2 5 5 9 32 ?_
  decide +kernel

theorem step420671 : Forces 13 101 15 [1,7,9,11,12,3,10,0,5,14,4,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step381325 : Forces 13 101 14 [1,7,9,11,12,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step420669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420670⟩, True.intro⟩, step420671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309568 : Forces 13 101 13 [1,7,9,11,12,3,10,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381325
  decide +kernel

theorem step309569 : Forces 13 101 13 [1,7,9,11,0,3,10,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309570 : Forces 13 101 13 [1,7,9,11,0,3,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216746 : Forces 13 101 12 [1,7,9,11,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309568⟩, True.intro⟩, True.intro⟩, step309569⟩, True.intro⟩, step309570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309571 : Forces 13 101 13 [1,7,9,0,11,3,10,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step439519 : Forces 13 101 16 [1,7,9,12,11,3,10,0,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step439520 : Forces 13 101 16 [1,7,9,12,11,3,10,15,5,0,4,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step439521 : Forces 13 101 16 [1,7,9,12,11,3,10,0,5,15,4,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step420672 : Forces 13 101 15 [1,7,9,12,11,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step439519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step439520⟩, True.intro⟩, step439521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step381326 : Forces 13 101 14 [1,7,9,12,11,3,10,0,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step420672
  decide +kernel

theorem step309572 : Forces 13 101 13 [1,7,9,12,11,3,10,0,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step381326
  decide +kernel

theorem step309573 : Forces 13 101 13 [1,7,9,0,11,3,10,12,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step309574 : Forces 13 101 13 [1,7,9,0,11,3,10,0,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216747 : Forces 13 101 12 [1,7,9,0,11,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step309571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309573⟩, True.intro⟩, step309574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216748 : Forces 13 101 12 [1,7,9,0,0,3,10,11,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step216749 : Forces 13 101 12 [1,7,9,0,0,3,10,0,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139564 : Forces 13 101 11 [1,7,9,0,0,3,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step216745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216746⟩, step216747⟩, True.intro⟩, True.intro⟩, step216748⟩, True.intro⟩, step216749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216750 : Forces 13 101 12 [1,7,9,0,0,3,0,10,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step309575 : Forces 13 101 13 [1,7,9,11,0,3,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step309576 : Forces 13 101 13 [1,7,9,11,12,3,0,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309577 : Forces 13 101 13 [1,7,9,11,0,3,12,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309578 : Forces 13 101 13 [1,7,9,11,0,3,0,10,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216751 : Forces 13 101 12 [1,7,9,11,0,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309576⟩, True.intro⟩, step309577⟩, True.intro⟩, True.intro⟩, step309578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309579 : Forces 13 101 13 [1,7,9,0,11,3,0,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step381327 : Forces 13 101 14 [1,7,9,12,11,3,0,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step381328 : Forces 13 101 14 [1,7,9,12,11,3,13,10,5,0,4,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step381329 : Forces 13 101 14 [1,7,9,12,11,3,0,10,5,13,4,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step309580 : Forces 13 101 13 [1,7,9,12,11,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step381327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step381328⟩, True.intro⟩, True.intro⟩, step381329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309581 : Forces 13 101 13 [1,7,9,0,11,3,12,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step309582 : Forces 13 101 13 [1,7,9,0,11,3,0,10,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216752 : Forces 13 101 12 [1,7,9,0,11,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309580⟩, True.intro⟩, True.intro⟩, step309581⟩, True.intro⟩, True.intro⟩, step309582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step309583 : Forces 13 101 13 [1,7,9,0,0,3,11,10,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step309584 : Forces 13 101 13 [1,7,9,12,0,3,11,10,5,0,4,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step309585 : Forces 13 101 13 [1,7,9,0,12,3,11,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step309586 : Forces 13 101 13 [1,7,9,0,0,3,11,10,5,12,4,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step216753 : Forces 13 101 12 [1,7,9,0,0,3,11,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step309583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step309584⟩, step309585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step309586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216754 : Forces 13 101 12 [1,7,9,0,0,3,0,10,5,11,4,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step139565 : Forces 13 101 11 [1,7,9,0,0,3,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step216750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216751⟩, step216752⟩, True.intro⟩, step216753⟩, True.intro⟩, True.intro⟩, step216754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139566 : Forces 13 101 11 [1,7,9,0,0,3,0,0,5,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step79169 : Forces 13 101 10 [1,7,9,0,0,3,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step139561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139562⟩, step139563⟩, True.intro⟩, step139564⟩, step139565⟩, True.intro⟩, step139566⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
