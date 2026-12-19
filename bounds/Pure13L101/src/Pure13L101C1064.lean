import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34648 : Forces 13 101 9 [1,0,3,0,0,7,0,0,5,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step133534 : Forces 13 101 11 [1,8,3,0,0,7,0,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step133535 : Forces 13 101 11 [1,8,3,10,0,7,0,0,5,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step376363 : Forces 13 101 14 [1,8,3,0,10,7,0,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step376364 : Forces 13 101 14 [1,8,3,13,10,7,0,0,5,0,4,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step417832 : Forces 13 101 15 [1,8,3,0,10,7,13,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417833 : Forces 13 101 15 [1,8,3,14,10,7,13,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438400 : Forces 13 101 16 [1,8,3,0,10,7,13,14,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438401 : Forces 13 101 16 [1,8,3,15,10,7,13,14,5,0,4,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step438402 : Forces 13 101 16 [1,8,3,0,10,7,13,14,5,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step417834 : Forces 13 101 15 [1,8,3,0,10,7,13,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step438400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417835 : Forces 13 101 15 [1,8,3,0,10,7,13,0,5,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step376365 : Forces 13 101 14 [1,8,3,0,10,7,13,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417834⟩, True.intro⟩, step417835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417836 : Forces 13 101 15 [1,8,3,0,10,7,0,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417837 : Forces 13 101 15 [1,8,3,14,10,7,0,13,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step438403 : Forces 13 101 16 [1,8,3,0,10,7,14,13,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438404 : Forces 13 101 16 [1,8,3,15,10,7,14,13,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438405 : Forces 13 101 16 [1,8,3,0,10,7,14,13,5,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417838 : Forces 13 101 15 [1,8,3,0,10,7,14,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step438403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438405⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417839 : Forces 13 101 15 [1,8,3,0,10,7,0,13,5,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376366 : Forces 13 101 14 [1,8,3,0,10,7,0,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step417836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417837⟩, True.intro⟩, True.intro⟩, step417838⟩, True.intro⟩, True.intro⟩, step417839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376367 : Forces 13 101 14 [1,8,3,0,10,7,0,0,5,13,4,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step301674 : Forces 13 101 13 [1,8,3,0,10,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step376363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376364⟩, True.intro⟩, True.intro⟩, step376365⟩, step376366⟩, True.intro⟩, step376367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209522 : Forces 13 101 12 [1,8,3,0,10,7,0,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301674
  decide +kernel

theorem step133536 : Forces 13 101 11 [1,8,3,0,10,7,0,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209522
  decide +kernel

theorem step376368 : Forces 13 101 14 [1,8,3,0,0,7,10,0,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step417840 : Forces 13 101 15 [1,8,3,13,0,7,10,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step438406 : Forces 13 101 16 [1,8,3,13,14,7,10,0,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step438407 : Forces 13 101 16 [1,8,3,13,14,7,10,15,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step438408 : Forces 13 101 16 [1,8,3,13,14,7,10,0,5,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step417841 : Forces 13 101 15 [1,8,3,13,14,7,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step438406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438407⟩, True.intro⟩, step438408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417842 : Forces 13 101 15 [1,8,3,13,0,7,10,14,5,0,4,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step417843 : Forces 13 101 15 [1,8,3,13,0,7,10,0,5,14,4,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step376369 : Forces 13 101 14 [1,8,3,13,0,7,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417841⟩, True.intro⟩, True.intro⟩, step417842⟩, True.intro⟩, step417843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417844 : Forces 13 101 15 [1,8,3,0,13,7,10,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417845 : Forces 13 101 15 [1,8,3,14,13,7,10,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step438409 : Forces 13 101 16 [1,8,3,0,13,7,10,14,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438410 : Forces 13 101 16 [1,8,3,15,13,7,10,14,5,0,4,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step438411 : Forces 13 101 16 [1,8,3,0,13,7,10,14,5,15,4,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step417846 : Forces 13 101 15 [1,8,3,0,13,7,10,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step438409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438410⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417847 : Forces 13 101 15 [1,8,3,0,13,7,10,0,5,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376370 : Forces 13 101 14 [1,8,3,0,13,7,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417846⟩, True.intro⟩, step417847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417848 : Forces 13 101 15 [1,8,3,0,0,7,10,13,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417849 : Forces 13 101 15 [1,8,3,14,0,7,10,13,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step438412 : Forces 13 101 16 [1,8,3,0,14,7,10,13,5,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438413 : Forces 13 101 16 [1,8,3,15,14,7,10,13,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step438414 : Forces 13 101 16 [1,8,3,0,14,7,10,13,5,15,4,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step417850 : Forces 13 101 15 [1,8,3,0,14,7,10,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step438412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438413⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417851 : Forces 13 101 15 [1,8,3,0,0,7,10,13,5,14,4,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step376371 : Forces 13 101 14 [1,8,3,0,0,7,10,13,5,0,4,2] [] Required := by
  refine splitGap ?_ step417848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417849⟩, step417850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376372 : Forces 13 101 14 [1,8,3,0,0,7,10,0,5,13,4,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step301675 : Forces 13 101 13 [1,8,3,0,0,7,10,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step376368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376369⟩, step376370⟩, True.intro⟩, True.intro⟩, step376371⟩, True.intro⟩, step376372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209523 : Forces 13 101 12 [1,8,3,0,0,7,10,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301675
  decide +kernel

theorem step133537 : Forces 13 101 11 [1,8,3,0,0,7,10,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209523
  decide +kernel

theorem step376373 : Forces 13 101 14 [1,8,3,0,0,7,0,10,5,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step376374 : Forces 13 101 14 [1,8,3,13,0,7,0,10,5,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step417852 : Forces 13 101 15 [1,8,3,0,13,7,0,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417853 : Forces 13 101 15 [1,8,3,14,13,7,0,10,5,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step446586 : Forces 13 101 17 [1,8,3,0,13,7,14,10,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446587 : Forces 13 101 17 [1,8,3,16,13,7,14,10,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step446588 : Forces 13 101 17 [1,8,3,0,13,7,14,10,5,16,4,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step438415 : Forces 13 101 16 [1,8,3,0,13,7,14,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step446586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417854 : Forces 13 101 15 [1,8,3,0,13,7,14,10,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438415
  decide +kernel

theorem step417855 : Forces 13 101 15 [1,8,3,0,13,7,0,10,5,14,4,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step376375 : Forces 13 101 14 [1,8,3,0,13,7,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step417852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417853⟩, True.intro⟩, True.intro⟩, step417854⟩, True.intro⟩, True.intro⟩, step417855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417856 : Forces 13 101 15 [1,8,3,0,0,7,13,10,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417857 : Forces 13 101 15 [1,8,3,14,0,7,13,10,5,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step446589 : Forces 13 101 17 [1,8,3,0,14,7,13,10,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446590 : Forces 13 101 17 [1,8,3,16,14,7,13,10,5,0,4,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step446591 : Forces 13 101 17 [1,8,3,0,14,7,13,10,5,16,4,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step438416 : Forces 13 101 16 [1,8,3,0,14,7,13,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step446589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417858 : Forces 13 101 15 [1,8,3,0,14,7,13,10,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438416
  decide +kernel

theorem step417859 : Forces 13 101 15 [1,8,3,0,0,7,13,10,5,14,4,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step376376 : Forces 13 101 14 [1,8,3,0,0,7,13,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step417856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417857⟩, step417858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376377 : Forces 13 101 14 [1,8,3,0,0,7,0,10,5,13,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x4473986922106),(3334,p 0x162108)] ?_
  decide +kernel

theorem step301676 : Forces 13 101 13 [1,8,3,0,0,7,0,10,5,0,4,2] [] Required := by
  refine splitGap ?_ step376373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376374⟩, step376375⟩, True.intro⟩, step376376⟩, True.intro⟩, True.intro⟩, step376377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209524 : Forces 13 101 12 [1,8,3,0,0,7,0,10,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301676
  decide +kernel

theorem step133538 : Forces 13 101 11 [1,8,3,0,0,7,0,10,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209524
  decide +kernel

theorem step133539 : Forces 13 101 11 [1,8,3,0,0,7,0,0,5,10,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x4cf1ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step73985 : Forces 13 101 10 [1,8,3,0,0,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133535⟩, step133536⟩, True.intro⟩, step133537⟩, step133538⟩, True.intro⟩, step133539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34649 : Forces 13 101 9 [1,8,3,0,0,7,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73985
  decide +kernel

theorem step34650 : Forces 13 101 9 [1,0,3,8,0,7,0,0,5,0,4,2] [] Required := by
  refine priced 10000 [(577,p 0x32629255324e61e314818a3122082),(192,p 0x32629255320e61e314818a3122082),(193,p 0x3262924d320e61e314818a3122082),(384,p 0x3262924d320e61e314814a3122082),(192,p 0x3262924d320e61a314814a3122082),(193,p 0x4cf1ce60e1882)] ?_
  decide +kernel

theorem step73986 : Forces 13 101 10 [1,0,3,0,8,7,0,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step209525 : Forces 13 101 12 [1,9,3,0,8,7,0,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step209526 : Forces 13 101 12 [1,9,3,11,8,7,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step417860 : Forces 13 101 15 [1,9,3,0,8,7,11,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417861 : Forces 13 101 15 [1,9,3,14,8,7,11,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step446592 : Forces 13 101 17 [1,9,3,0,8,7,11,14,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446593 : Forces 13 101 17 [1,9,3,16,8,7,11,14,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step446594 : Forces 13 101 17 [1,9,3,0,8,7,11,14,5,16,4,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step438417 : Forces 13 101 16 [1,9,3,0,8,7,11,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step446592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417862 : Forces 13 101 15 [1,9,3,0,8,7,11,14,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438417
  decide +kernel

theorem step417863 : Forces 13 101 15 [1,9,3,0,8,7,11,0,5,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step376378 : Forces 13 101 14 [1,9,3,0,8,7,11,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417862⟩, True.intro⟩, step417863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301677 : Forces 13 101 13 [1,9,3,0,8,7,11,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376378
  decide +kernel

theorem step209527 : Forces 13 101 12 [1,9,3,0,8,7,11,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301677
  decide +kernel

theorem step417864 : Forces 13 101 15 [1,9,3,0,8,7,0,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417865 : Forces 13 101 15 [1,9,3,14,8,7,0,11,5,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step449893 : Forces 13 101 18 [1,9,3,0,8,7,14,11,5,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449894 : Forces 13 101 18 [1,9,3,17,8,7,14,11,5,0,4,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step449895 : Forces 13 101 18 [1,9,3,0,8,7,14,11,5,17,4,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step446595 : Forces 13 101 17 [1,9,3,0,8,7,14,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step449893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438418 : Forces 13 101 16 [1,9,3,0,8,7,14,11,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446595
  decide +kernel

theorem step417866 : Forces 13 101 15 [1,9,3,0,8,7,14,11,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438418
  decide +kernel

theorem step417867 : Forces 13 101 15 [1,9,3,0,8,7,0,11,5,14,4,2] [] Required := by
  refine priced 2 [(1,p 0xf1ce6122106)] ?_
  decide +kernel

theorem step376379 : Forces 13 101 14 [1,9,3,0,8,7,0,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step417864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417865⟩, True.intro⟩, True.intro⟩, step417866⟩, True.intro⟩, True.intro⟩, step417867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301678 : Forces 13 101 13 [1,9,3,0,8,7,0,11,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376379
  decide +kernel

theorem step209528 : Forces 13 101 12 [1,9,3,0,8,7,0,11,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301678
  decide +kernel

theorem step209529 : Forces 13 101 12 [1,9,3,0,8,7,0,0,5,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step133540 : Forces 13 101 11 [1,9,3,0,8,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step209525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209526⟩, True.intro⟩, True.intro⟩, step209527⟩, step209528⟩, True.intro⟩, step209529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73987 : Forces 13 101 10 [1,9,3,0,8,7,0,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133540
  decide +kernel

theorem step73988 : Forces 13 101 10 [1,0,3,9,8,7,0,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step133541 : Forces 13 101 11 [1,0,3,0,8,7,9,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301679 : Forces 13 101 13 [1,10,3,0,8,7,9,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301680 : Forces 13 101 13 [1,10,3,12,8,7,9,0,5,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step450661 : Forces 13 101 19 [1,10,3,0,8,7,9,12,5,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450662 : Forces 13 101 19 [1,10,3,18,8,7,9,12,5,0,4,2] [] Required := by
  refine collision 3 5 6 9 26 ?_
  decide +kernel

theorem step450663 : Forces 13 101 19 [1,10,3,0,8,7,9,12,5,18,4,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step449896 : Forces 13 101 18 [1,10,3,0,8,7,9,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step450661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446596 : Forces 13 101 17 [1,10,3,0,8,7,9,12,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step449896
  decide +kernel

theorem step438419 : Forces 13 101 16 [1,10,3,0,8,7,9,12,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step446596
  decide +kernel

theorem step417868 : Forces 13 101 15 [1,10,3,0,8,7,9,12,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438419
  decide +kernel

theorem step376380 : Forces 13 101 14 [1,10,3,0,8,7,9,12,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417868
  decide +kernel

theorem step301681 : Forces 13 101 13 [1,10,3,0,8,7,9,12,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376380
  decide +kernel

theorem step301682 : Forces 13 101 13 [1,10,3,0,8,7,9,0,5,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step209530 : Forces 13 101 12 [1,10,3,0,8,7,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step301679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301681⟩, True.intro⟩, step301682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133542 : Forces 13 101 11 [1,10,3,0,8,7,9,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209530
  decide +kernel

theorem step133543 : Forces 13 101 11 [1,0,3,10,8,7,9,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133544 : Forces 13 101 11 [1,0,3,0,8,7,9,10,5,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133545 : Forces 13 101 11 [1,0,3,0,8,7,9,0,5,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step73989 : Forces 13 101 10 [1,0,3,0,8,7,9,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133542⟩, True.intro⟩, step133543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133544⟩, True.intro⟩, step133545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133546 : Forces 13 101 11 [1,0,3,0,8,7,0,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133547 : Forces 13 101 11 [1,10,3,0,8,7,0,9,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133548 : Forces 13 101 11 [1,0,3,10,8,7,0,9,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step209531 : Forces 13 101 12 [1,0,3,0,8,7,10,9,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209532 : Forces 13 101 12 [1,11,3,0,8,7,10,9,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step209533 : Forces 13 101 12 [1,0,3,11,8,7,10,9,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step209534 : Forces 13 101 12 [1,0,3,0,8,7,10,9,5,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step133549 : Forces 13 101 11 [1,0,3,0,8,7,10,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step209531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209532⟩, True.intro⟩, step209533⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133550 : Forces 13 101 11 [1,0,3,0,8,7,0,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73990 : Forces 13 101 10 [1,0,3,0,8,7,0,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step133546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133547⟩, True.intro⟩, step133548⟩, True.intro⟩, True.intro⟩, step133549⟩, True.intro⟩, True.intro⟩, step133550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73991 : Forces 13 101 10 [1,0,3,0,8,7,0,0,5,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step34651 : Forces 13 101 9 [1,0,3,0,8,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step73986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73987⟩, True.intro⟩, step73988⟩, True.intro⟩, True.intro⟩, step73989⟩, step73990⟩, True.intro⟩, step73991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73992 : Forces 13 101 10 [1,0,3,0,0,7,8,0,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step209535 : Forces 13 101 12 [1,9,3,0,0,7,8,0,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step209536 : Forces 13 101 12 [1,9,3,11,0,7,8,0,5,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c3c62902946),(1666,p 0x4210)] ?_
  decide +kernel

theorem step417869 : Forces 13 101 15 [1,9,3,0,11,7,8,0,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417870 : Forces 13 101 15 [1,9,3,14,11,7,8,0,5,0,4,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step446597 : Forces 13 101 17 [1,9,3,0,11,7,8,14,5,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446598 : Forces 13 101 17 [1,9,3,16,11,7,8,14,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step446599 : Forces 13 101 17 [1,9,3,0,11,7,8,14,5,16,4,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step438420 : Forces 13 101 16 [1,9,3,0,11,7,8,14,5,0,4,2] [] Required := by
  refine splitGap ?_ step446597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417871 : Forces 13 101 15 [1,9,3,0,11,7,8,14,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step438420
  decide +kernel

theorem step417872 : Forces 13 101 15 [1,9,3,0,11,7,8,0,5,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376381 : Forces 13 101 14 [1,9,3,0,11,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step417869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417871⟩, True.intro⟩, step417872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301683 : Forces 13 101 13 [1,9,3,0,11,7,8,0,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376381
  decide +kernel

theorem step209537 : Forces 13 101 12 [1,9,3,0,11,7,8,0,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301683
  decide +kernel

theorem step417873 : Forces 13 101 15 [1,9,3,0,0,7,8,11,5,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417874 : Forces 13 101 15 [1,9,3,14,0,7,8,11,5,0,4,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step449897 : Forces 13 101 18 [1,9,3,0,14,7,8,11,5,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449898 : Forces 13 101 18 [1,9,3,17,14,7,8,11,5,0,4,2] [] Required := by
  refine collision 3 5 5 9 31 ?_
  decide +kernel

theorem step449899 : Forces 13 101 18 [1,9,3,0,14,7,8,11,5,17,4,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step446600 : Forces 13 101 17 [1,9,3,0,14,7,8,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step449897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438421 : Forces 13 101 16 [1,9,3,0,14,7,8,11,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step446600
  decide +kernel

theorem step417875 : Forces 13 101 15 [1,9,3,0,14,7,8,11,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step438421
  decide +kernel

theorem step417876 : Forces 13 101 15 [1,9,3,0,0,7,8,11,5,14,4,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step376382 : Forces 13 101 14 [1,9,3,0,0,7,8,11,5,0,4,2] [] Required := by
  refine splitGap ?_ step417873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417874⟩, step417875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301684 : Forces 13 101 13 [1,9,3,0,0,7,8,11,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376382
  decide +kernel

theorem step209538 : Forces 13 101 12 [1,9,3,0,0,7,8,11,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301684
  decide +kernel

theorem step209539 : Forces 13 101 12 [1,9,3,0,0,7,8,0,5,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step133551 : Forces 13 101 11 [1,9,3,0,0,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step209535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209536⟩, step209537⟩, True.intro⟩, True.intro⟩, step209538⟩, True.intro⟩, step209539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73993 : Forces 13 101 10 [1,9,3,0,0,7,8,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133551
  decide +kernel

theorem step73994 : Forces 13 101 10 [1,0,3,9,0,7,8,0,5,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x1931492a4a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314818a3122082),(1,p 0x193149264a0e25061a294814a3122082)] ?_
  decide +kernel

theorem step133552 : Forces 13 101 11 [1,0,3,0,9,7,8,0,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step301685 : Forces 13 101 13 [1,10,3,0,9,7,8,0,5,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step301686 : Forces 13 101 13 [1,10,3,12,9,7,8,0,5,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step450664 : Forces 13 101 19 [1,10,3,0,9,7,8,12,5,0,4,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450665 : Forces 13 101 19 [1,10,3,18,9,7,8,12,5,0,4,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step450666 : Forces 13 101 19 [1,10,3,0,9,7,8,12,5,18,4,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step449900 : Forces 13 101 18 [1,10,3,0,9,7,8,12,5,0,4,2] [] Required := by
  refine splitGap ?_ step450664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446601 : Forces 13 101 17 [1,10,3,0,9,7,8,12,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step449900
  decide +kernel

theorem step438422 : Forces 13 101 16 [1,10,3,0,9,7,8,12,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446601
  decide +kernel

theorem step417877 : Forces 13 101 15 [1,10,3,0,9,7,8,12,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step438422
  decide +kernel

theorem step376383 : Forces 13 101 14 [1,10,3,0,9,7,8,12,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step417877
  decide +kernel

theorem step301687 : Forces 13 101 13 [1,10,3,0,9,7,8,12,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step376383
  decide +kernel

theorem step301688 : Forces 13 101 13 [1,10,3,0,9,7,8,0,5,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step209540 : Forces 13 101 12 [1,10,3,0,9,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step301685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301687⟩, True.intro⟩, step301688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133553 : Forces 13 101 11 [1,10,3,0,9,7,8,0,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step209540
  decide +kernel

theorem step133554 : Forces 13 101 11 [1,0,3,10,9,7,8,0,5,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step133555 : Forces 13 101 11 [1,0,3,0,9,7,8,10,5,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133556 : Forces 13 101 11 [1,0,3,0,9,7,8,0,5,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step73995 : Forces 13 101 10 [1,0,3,0,9,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step133552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133553⟩, True.intro⟩, step133554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133555⟩, True.intro⟩, step133556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133557 : Forces 13 101 11 [1,0,3,0,0,7,8,9,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133558 : Forces 13 101 11 [1,10,3,0,0,7,8,9,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step133559 : Forces 13 101 11 [1,0,3,10,0,7,8,9,5,0,4,2] [] Required := by
  refine priced 10002 [(1111,p 0x32629229481e314818a3122082),(556,p 0x1929491a294814a3122082)] ?_
  decide +kernel

theorem step133560 : Forces 13 101 11 [1,0,3,0,10,7,8,9,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step133561 : Forces 13 101 11 [1,0,3,0,0,7,8,9,5,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step73996 : Forces 13 101 10 [1,0,3,0,0,7,8,9,5,0,4,2] [] Required := by
  refine splitGap ?_ step133557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133558⟩, True.intro⟩, step133559⟩, step133560⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73997 : Forces 13 101 10 [1,0,3,0,0,7,8,0,5,9,4,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step34652 : Forces 13 101 9 [1,0,3,0,0,7,8,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step73992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73993⟩, True.intro⟩, step73994⟩, step73995⟩, True.intro⟩, True.intro⟩, step73996⟩, True.intro⟩, step73997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73998 : Forces 13 101 10 [1,0,3,0,0,7,0,8,5,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step73999 : Forces 13 101 10 [1,9,3,0,0,7,0,8,5,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step74000 : Forces 13 101 10 [1,0,3,9,0,7,0,8,5,0,4,2] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41324e622314818a3162882),(555,p 0x19314916a41324e61e314818a3122082),(556,p 0x294a2239cc14a50e1882)] ?_
  decide +kernel

theorem step133562 : Forces 13 101 11 [1,0,3,0,9,7,0,8,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133563 : Forces 13 101 11 [1,10,3,0,9,7,0,8,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133564 : Forces 13 101 11 [1,0,3,10,9,7,0,8,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step209541 : Forces 13 101 12 [1,0,3,0,9,7,10,8,5,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450932 : Forces 13 101 20 [1,11,3,0,9,7,10,8,5,0,4,2] [19] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450933 : Forces 13 101 20 [1,11,3,19,9,7,10,8,5,0,4,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step450934 : Forces 13 101 20 [1,11,3,0,9,7,10,8,5,19,4,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step450667 : Forces 13 101 19 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step450932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449901 : Forces 13 101 18 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine advance 6 8 ?_ step450667
  decide +kernel

theorem step446602 : Forces 13 101 17 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine advance 5 7 ?_ step449901
  decide +kernel

theorem step438423 : Forces 13 101 16 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446602
  decide +kernel

theorem step417878 : Forces 13 101 15 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine advance 0 3 ?_ step438423
  decide +kernel

theorem step376384 : Forces 13 101 14 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine advance 1 3 ?_ step417878
  decide +kernel

theorem step301689 : Forces 13 101 13 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine advance 7 9 ?_ step376384
  decide +kernel

theorem step209542 : Forces 13 101 12 [1,11,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine advance 0 2 ?_ step301689
  decide +kernel

theorem step209543 : Forces 13 101 12 [1,0,3,11,9,7,10,8,5,0,4,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step209544 : Forces 13 101 12 [1,0,3,0,9,7,10,8,5,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step133565 : Forces 13 101 11 [1,0,3,0,9,7,10,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step209541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209542⟩, True.intro⟩, step209543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133566 : Forces 13 101 11 [1,0,3,0,9,7,0,8,5,10,4,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step74001 : Forces 13 101 10 [1,0,3,0,9,7,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step133562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133563⟩, True.intro⟩, step133564⟩, True.intro⟩, True.intro⟩, step133565⟩, True.intro⟩, True.intro⟩, step133566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133567 : Forces 13 101 11 [1,0,3,0,0,7,9,8,5,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133568 : Forces 13 101 11 [1,10,3,0,0,7,9,8,5,0,4,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step133569 : Forces 13 101 11 [1,0,3,10,0,7,9,8,5,0,4,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step133570 : Forces 13 101 11 [1,0,3,0,10,7,9,8,5,0,4,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step133571 : Forces 13 101 11 [1,0,3,0,0,7,9,8,5,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step74002 : Forces 13 101 10 [1,0,3,0,0,7,9,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step133567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133568⟩, True.intro⟩, step133569⟩, step133570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74003 : Forces 13 101 10 [1,0,3,0,0,7,0,8,5,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step34653 : Forces 13 101 9 [1,0,3,0,0,7,0,8,5,0,4,2] [] Required := by
  refine splitGap ?_ step73998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73999⟩, True.intro⟩, step74000⟩, step74001⟩, True.intro⟩, step74002⟩, True.intro⟩, True.intro⟩, step74003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34654 : Forces 13 101 9 [1,0,3,0,0,7,0,0,5,8,4,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step15456 : Forces 13 101 8 [1,0,3,0,0,7,0,0,5,0,4,2] [] Required := by
  refine splitGap ?_ step34648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34649⟩, True.intro⟩, step34650⟩, step34651⟩, True.intro⟩, step34652⟩, step34653⟩, True.intro⟩, step34654⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
