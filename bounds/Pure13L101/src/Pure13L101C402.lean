import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5691 : Forces 13 101 7 [1,0,5,0,0,0,2,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step5692 : Forces 13 101 7 [1,6,5,0,0,0,2,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5693 : Forces 13 101 7 [1,0,5,6,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(80,p 0x65964c41cca6414820a31e3882),(6,p 0x65964c41c9a2414820a31e3882),(154,p 0x65964c41c9a241481ca3162882),(834,p 0x6594c941c89e314814a3122082),(349,p 0x6554c941c896294814a3122082),(160,p 0x329a2420e3cb14a40e1882)] ?_
  decide +kernel

theorem step27573 : Forces 13 101 9 [1,0,5,0,6,0,2,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step111896 : Forces 13 101 11 [1,8,5,0,6,0,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111897 : Forces 13 101 11 [1,8,5,10,6,0,2,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step111898 : Forces 13 101 11 [1,8,5,0,6,10,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(345,p 0x19653250712830841478e41852082902),(2069,p 0x65344841c2908),(1724,p 0x55344841c2108),(3793,p 0x4a52)] ?_
  decide +kernel

theorem step179600 : Forces 13 101 12 [1,8,5,0,6,0,2,10,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step179601 : Forces 13 101 12 [1,8,5,11,6,0,2,10,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step179602 : Forces 13 101 12 [1,8,5,0,6,11,2,10,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step433792 : Forces 13 101 16 [1,8,5,0,6,0,2,10,11,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step433793 : Forces 13 101 16 [1,8,5,15,6,0,2,10,11,0,4,3] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step433794 : Forces 13 101 16 [1,8,5,0,6,15,2,10,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step445075 : Forces 13 101 17 [1,8,5,0,6,0,2,10,11,15,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445076 : Forces 13 101 17 [1,8,5,16,6,0,2,10,11,15,4,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step445077 : Forces 13 101 17 [1,8,5,0,6,16,2,10,11,15,4,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step433795 : Forces 13 101 16 [1,8,5,0,6,0,2,10,11,15,4,3] [] Required := by
  refine splitGap ?_ step445075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445076⟩, True.intro⟩, step445077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408000 : Forces 13 101 15 [1,8,5,0,6,0,2,10,11,0,4,3] [] Required := by
  refine splitGap ?_ step433792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433793⟩, True.intro⟩, step433794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357226 : Forces 13 101 14 [1,8,5,0,6,0,2,10,11,0,4,3] [] Required := by
  refine advance 0 3 ?_ step408000
  decide +kernel

theorem step267577 : Forces 13 101 13 [1,8,5,0,6,0,2,10,11,0,4,3] [] Required := by
  refine advance 1 3 ?_ step357226
  decide +kernel

theorem step179603 : Forces 13 101 12 [1,8,5,0,6,0,2,10,11,0,4,3] [] Required := by
  refine advance 6 8 ?_ step267577
  decide +kernel

theorem step179604 : Forces 13 101 12 [1,8,5,0,6,0,2,10,0,11,4,3] [] Required := by
  refine priced 5 [(1,p 0x4a521cc6162106),(1,p 0x1294873182108),(1,p 0x1294863182108),(2,p 0x4a52)] ?_
  decide +kernel

theorem step111899 : Forces 13 101 11 [1,8,5,0,6,0,2,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step179600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179601⟩, True.intro⟩, step179602⟩, True.intro⟩, True.intro⟩, step179603⟩, step179604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179605 : Forces 13 101 12 [1,8,5,0,6,0,2,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179606 : Forces 13 101 12 [1,8,5,11,6,0,2,0,10,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step179607 : Forces 13 101 12 [1,8,5,0,6,11,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179608 : Forces 13 101 12 [1,8,5,0,6,0,2,11,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179609 : Forces 13 101 12 [1,8,5,0,6,0,2,0,10,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111900 : Forces 13 101 11 [1,8,5,0,6,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step179605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179606⟩, True.intro⟩, step179607⟩, True.intro⟩, step179608⟩, True.intro⟩, step179609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111901 : Forces 13 101 11 [1,8,5,0,6,0,2,0,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step59450 : Forces 13 101 10 [1,8,5,0,6,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111897⟩, True.intro⟩, step111898⟩, True.intro⟩, step111899⟩, step111900⟩, step111901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27574 : Forces 13 101 9 [1,8,5,0,6,0,2,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59450
  decide +kernel

theorem step27575 : Forces 13 101 9 [1,0,5,8,6,0,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(156,p 0x32cb2620e4c8314418820c3162882),(157,p 0x32cae520e4c8314418820c3162882),(156,p 0x32cae520e44831441881cc3162882),(156,p 0x19653250722398a18c4122082),(781,p 0xcae992838f1cc5122082),(157,p 0x329a2420e18c60e1882)] ?_
  decide +kernel

theorem step27576 : Forces 13 101 9 [1,0,5,0,6,8,2,0,0,0,4,3] [] Required := by
  refine priced 10001 [(625,p 0x32caa520e250612828f1c83162882),(417,p 0x19653250710830b14830e1882),(833,p 0x329a2420e10840e1882)] ?_
  decide +kernel

theorem step59451 : Forces 13 101 10 [1,0,5,0,6,0,2,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step59452 : Forces 13 101 10 [1,9,5,0,6,0,2,8,0,0,4,3] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step59453 : Forces 13 101 10 [1,0,5,9,6,0,2,8,0,0,4,3] [] Required := by
  refine priced 10000 [(937,p 0x1964b4a0524e448314398818c3162882),(313,p 0x65725281293911cc5162882)] ?_
  decide +kernel

theorem step59454 : Forces 13 101 10 [1,0,5,0,6,9,2,8,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step59455 : Forces 13 101 10 [1,0,5,0,6,0,2,8,9,0,4,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step179610 : Forces 13 101 12 [1,0,5,0,6,0,2,8,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step179611 : Forces 13 101 12 [1,11,5,0,6,0,2,8,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step179612 : Forces 13 101 12 [1,0,5,11,6,0,2,8,0,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step179613 : Forces 13 101 12 [1,0,5,0,6,11,2,8,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179614 : Forces 13 101 12 [1,0,5,0,6,0,2,8,11,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step111902 : Forces 13 101 11 [1,0,5,0,6,0,2,8,0,9,4,3] [] Required := by
  refine splitGap ?_ step179610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step179611⟩, True.intro⟩, step179612⟩, True.intro⟩, step179613⟩, True.intro⟩, True.intro⟩, step179614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59456 : Forces 13 101 10 [1,0,5,0,6,0,2,8,0,9,4,3] [] Required := by
  refine advance 6 8 ?_ step111902
  decide +kernel

theorem step27577 : Forces 13 101 9 [1,0,5,0,6,0,2,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step59451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59452⟩, True.intro⟩, step59453⟩, True.intro⟩, step59454⟩, True.intro⟩, True.intro⟩, step59455⟩, step59456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59457 : Forces 13 101 10 [1,0,5,0,6,0,2,0,8,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179615 : Forces 13 101 12 [1,9,5,0,6,0,2,0,8,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179616 : Forces 13 101 12 [1,9,5,11,6,0,2,0,8,0,4,3] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step267578 : Forces 13 101 13 [1,9,5,0,6,11,2,0,8,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267579 : Forces 13 101 13 [1,9,5,12,6,11,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step267580 : Forces 13 101 13 [1,9,5,0,6,11,2,12,8,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267581 : Forces 13 101 13 [1,9,5,0,6,11,2,0,8,12,4,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step179617 : Forces 13 101 12 [1,9,5,0,6,11,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step267578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267580⟩, True.intro⟩, step267581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179618 : Forces 13 101 12 [1,9,5,0,6,0,2,11,8,0,4,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step179619 : Forces 13 101 12 [1,9,5,0,6,0,2,0,8,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111903 : Forces 13 101 11 [1,9,5,0,6,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step179615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179616⟩, True.intro⟩, step179617⟩, True.intro⟩, step179618⟩, True.intro⟩, step179619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59458 : Forces 13 101 10 [1,9,5,0,6,0,2,0,8,0,4,3] [] Required := by
  refine advance 0 2 ?_ step111903
  decide +kernel

theorem step59459 : Forces 13 101 10 [1,0,5,9,6,0,2,0,8,0,4,3] [] Required := by
  refine priced 10002 [(124,p 0x19314932620e4c9314498824c3224082),(299,p 0x19314932620e4c831439881cc3162882),(348,p 0xc98a493250722398a18c4162882),(125,p 0x64c524992838f1cc5162882),(348,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step111904 : Forces 13 101 11 [1,0,5,0,6,9,2,0,8,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step111905 : Forces 13 101 11 [1,10,5,0,6,9,2,0,8,0,4,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step111906 : Forces 13 101 11 [1,0,5,10,6,9,2,0,8,0,4,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step111907 : Forces 13 101 11 [1,0,5,0,6,9,2,10,8,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step111908 : Forces 13 101 11 [1,0,5,0,6,9,2,0,8,10,4,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step59460 : Forces 13 101 10 [1,0,5,0,6,9,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step111904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111905⟩, True.intro⟩, step111906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111907⟩, True.intro⟩, step111908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59461 : Forces 13 101 10 [1,0,5,0,6,0,2,9,8,0,4,3] [] Required := by
  refine priced 196 [(13,p 0x19314918a40c51c99262911c83162882),(3,p 0x19314918a40c51c990628b1483162882),(1,p 0x64a524890628b10830e1882)] ?_
  decide +kernel

theorem step59462 : Forces 13 101 10 [1,0,5,0,6,0,2,0,8,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27578 : Forces 13 101 9 [1,0,5,0,6,0,2,0,8,0,4,3] [] Required := by
  refine splitGap ?_ step59457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59458⟩, True.intro⟩, step59459⟩, True.intro⟩, step59460⟩, True.intro⟩, step59461⟩, True.intro⟩, step59462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59463 : Forces 13 101 10 [1,0,5,0,6,0,2,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step59464 : Forces 13 101 10 [1,9,5,0,6,0,2,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step59465 : Forces 13 101 10 [1,0,5,9,6,0,2,0,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step59466 : Forces 13 101 10 [1,0,5,0,6,9,2,0,0,8,4,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step111909 : Forces 13 101 11 [1,0,5,0,6,0,2,9,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step111910 : Forces 13 101 11 [1,10,5,0,6,0,2,9,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step111911 : Forces 13 101 11 [1,0,5,10,6,0,2,9,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step111912 : Forces 13 101 11 [1,0,5,0,6,10,2,9,0,8,4,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step111913 : Forces 13 101 11 [1,0,5,0,6,0,2,9,10,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step59467 : Forces 13 101 10 [1,0,5,0,6,0,2,9,0,8,4,3] [] Required := by
  refine splitGap ?_ step111909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111910⟩, True.intro⟩, step111911⟩, True.intro⟩, step111912⟩, True.intro⟩, True.intro⟩, step111913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59468 : Forces 13 101 10 [1,0,5,0,6,0,2,0,9,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27579 : Forces 13 101 9 [1,0,5,0,6,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step59463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59464⟩, True.intro⟩, step59465⟩, True.intro⟩, step59466⟩, True.intro⟩, step59467⟩, step59468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12626 : Forces 13 101 8 [1,0,5,0,6,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step27573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27574⟩, True.intro⟩, step27575⟩, True.intro⟩, step27576⟩, True.intro⟩, step27577⟩, step27578⟩, step27579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5694 : Forces 13 101 7 [1,0,5,0,6,0,2,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12626
  decide +kernel

theorem step59469 : Forces 13 101 10 [1,0,5,0,0,6,2,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step59470 : Forces 13 101 10 [1,9,5,0,0,6,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x32ba64a0e21061e58841842082102),(1428,p 0x5d344841c7922106),(1429,p 0x4a52)] ?_
  decide +kernel

theorem step59471 : Forces 13 101 10 [1,0,5,9,0,6,2,0,0,0,4,3] [] Required := by
  refine priced 9996 [(192,p 0x32cb2620e310626414820a31e3882),(193,p 0x32ca64a0e21061e314814a3122082),(769,p 0x19653250710830f18a4122082),(192,p 0x19553250710830f18a4122082),(192,p 0x65344841c420c18a50e1882)] ?_
  decide +kernel

theorem step59472 : Forces 13 101 10 [1,0,5,0,9,6,2,0,0,0,4,3] [] Required := by
  refine priced 10000 [(224,p 0x32cb2620e310618829320831e3882),(298,p 0x32ca64a0e250610828f1c83122082),(1381,p 0xca6890838910830e1882),(37,p 0x2a4a52)] ?_
  decide +kernel

theorem step59473 : Forces 13 101 10 [1,0,5,0,0,6,2,9,0,0,4,3] [] Required := by
  refine priced 10000 [(313,p 0x32c98940c49c624c4d120831e3882),(138,p 0x32c98940c49c5a4c4511c83162882),(487,p 0x194c94a04a4e3c910830e1882),(312,p 0x324a522c910830e1882),(486,p 0x2e4a522c910830e1882)] ?_
  decide +kernel

theorem step111914 : Forces 13 101 11 [1,0,5,0,0,6,2,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step267582 : Forces 13 101 13 [1,10,5,0,0,6,2,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step267583 : Forces 13 101 13 [1,10,5,12,0,6,2,0,9,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e3948)] ?_
  decide +kernel

theorem step357227 : Forces 13 101 14 [1,10,5,0,12,6,2,0,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step357228 : Forces 13 101 14 [1,10,5,13,12,6,2,0,9,0,4,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step357229 : Forces 13 101 14 [1,10,5,0,12,6,2,13,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step357230 : Forces 13 101 14 [1,10,5,0,12,6,2,0,9,13,4,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step267584 : Forces 13 101 13 [1,10,5,0,12,6,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step357227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357229⟩, True.intro⟩, step357230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267585 : Forces 13 101 13 [1,10,5,0,0,6,2,12,9,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x192d491e58841842082102),(1,p 0x64a5247962106),(1,p 0x162108)] ?_
  decide +kernel

theorem step267586 : Forces 13 101 13 [1,10,5,0,0,6,2,0,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179620 : Forces 13 101 12 [1,10,5,0,0,6,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step267582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267583⟩, step267584⟩, True.intro⟩, True.intro⟩, step267585⟩, True.intro⟩, step267586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111915 : Forces 13 101 11 [1,10,5,0,0,6,2,0,9,0,4,3] [] Required := by
  refine advance 0 2 ?_ step179620
  decide +kernel

theorem step111916 : Forces 13 101 11 [1,0,5,10,0,6,2,0,9,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step111917 : Forces 13 101 11 [1,0,5,0,10,6,2,0,9,0,4,3] [] Required := by
  refine priced 40 [(4,p 0x193149264a0e250610828f1483122082),(2,p 0xc98a493250710830b10830e1882),(1,p 0x64a524890838910830e1882)] ?_
  decide +kernel

theorem step111918 : Forces 13 101 11 [1,0,5,0,0,6,2,10,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step111919 : Forces 13 101 11 [1,0,5,0,0,6,2,0,9,10,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step59474 : Forces 13 101 10 [1,0,5,0,0,6,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step111914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111915⟩, True.intro⟩, step111916⟩, step111917⟩, True.intro⟩, True.intro⟩, step111918⟩, True.intro⟩, step111919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59475 : Forces 13 101 10 [1,0,5,0,0,6,2,0,0,9,4,3] [] Required := by
  refine priced 9998 [(333,p 0x195ca41c4a0c44f1c83122082),(800,p 0x194c941c420c3cd1083122082),(267,p 0x194c841c420c3cb10830e1882),(533,p 0x1344841c420c3c910830e1882)] ?_
  decide +kernel

theorem step27580 : Forces 13 101 9 [1,0,5,0,0,6,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step59469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59470⟩, True.intro⟩, step59471⟩, step59472⟩, True.intro⟩, True.intro⟩, step59473⟩, step59474⟩, step59475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12627 : Forces 13 101 8 [1,0,5,0,0,6,2,0,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step27580
  decide +kernel

theorem step5695 : Forces 13 101 7 [1,0,5,0,0,6,2,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12627
  decide +kernel

theorem step59476 : Forces 13 101 10 [1,0,5,0,0,0,2,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step59477 : Forces 13 101 10 [1,9,5,0,0,0,2,6,0,0,4,3] [] Required := by
  refine priced 10000 [(1000,p 0x32a92940949c89e58a41842082102),(333,p 0xca64a502527227922106),(1667,p 0xca64a5025271e5922106),(2333,p 0x294a)] ?_
  decide +kernel

theorem step59478 : Forces 13 101 10 [1,0,5,9,0,0,2,6,0,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x32c98940c49c9a241481ca3162882),(833,p 0x32a92940949c89e294814a3122082),(417,p 0x653252812938f14a50e1882)] ?_
  decide +kernel

theorem step111920 : Forces 13 101 11 [1,0,5,0,9,0,2,6,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step267587 : Forces 13 101 13 [1,10,5,0,9,0,2,6,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step267588 : Forces 13 101 13 [1,10,5,12,9,0,2,6,0,0,4,3] [] Required := by
  refine priced 10001 [(1429,p 0xcaa4a50252722398a),(1428,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step267589 : Forces 13 101 13 [1,10,5,0,9,12,2,6,0,0,4,3] [] Required := by
  refine priced 3 [(1,p 0xca64a502527162106)] ?_
  decide +kernel

theorem step267590 : Forces 13 101 13 [1,10,5,0,9,0,2,6,12,0,4,3] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931489041852082902),(416,p 0xc98a48c520628e4c931478a41852082902)] ?_
  decide +kernel

theorem step267591 : Forces 13 101 13 [1,10,5,0,9,0,2,6,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step179621 : Forces 13 101 12 [1,10,5,0,9,0,2,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step267587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267588⟩, True.intro⟩, step267589⟩, True.intro⟩, True.intro⟩, step267590⟩, step267591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111921 : Forces 13 101 11 [1,10,5,0,9,0,2,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step179621
  decide +kernel

theorem step111922 : Forces 13 101 11 [1,0,5,10,9,0,2,6,0,0,4,3] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0624e4c831441881cc3162882),(714,p 0x655252812939118c5122082),(477,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step111923 : Forces 13 101 11 [1,0,5,0,9,10,2,6,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step111924 : Forces 13 101 11 [1,0,5,0,9,0,2,6,10,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c99262911c83162882)] ?_
  decide +kernel

theorem step111925 : Forces 13 101 11 [1,0,5,0,9,0,2,6,0,10,4,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940c49c99062911c83162882),(715,p 0x94a4398c10840e1882)] ?_
  decide +kernel

theorem step59479 : Forces 13 101 10 [1,0,5,0,9,0,2,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step111920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111921⟩, True.intro⟩, step111922⟩, True.intro⟩, step111923⟩, True.intro⟩, True.intro⟩, step111924⟩, step111925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59480 : Forces 13 101 10 [1,0,5,0,0,9,2,6,0,0,4,3] [] Required := by
  refine priced 10000 [(313,p 0x32c98940c49c624c4d120831e3882),(138,p 0x32c98940c49c5a4c4511c83162882),(487,p 0x194c94a04a4e3c910830e1882),(312,p 0x324a522c910830e1882),(486,p 0x2e4a522c910830e1882)] ?_
  decide +kernel

theorem step59481 : Forces 13 101 10 [1,0,5,0,0,0,2,6,9,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x326292314818a3934d11c83162882),(384,p 0x326292314818a39344f1883162882),(385,p 0x16a5112c910830e1882)] ?_
  decide +kernel

theorem step59482 : Forces 13 101 10 [1,0,5,0,0,0,2,6,0,9,4,3] [] Required := by
  refine priced 10004 [(167,p 0x1931281893954511c83162882),(500,p 0x19312818939344f1883162882),(500,p 0x1294912c910830e1882),(666,p 0x12948f2c910830e1882)] ?_
  decide +kernel

theorem step27581 : Forces 13 101 9 [1,0,5,0,0,0,2,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step59476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59477⟩, True.intro⟩, step59478⟩, step59479⟩, step59480⟩, True.intro⟩, True.intro⟩, step59481⟩, step59482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12628 : Forces 13 101 8 [1,0,5,0,0,0,2,6,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step27581
  decide +kernel

theorem step5696 : Forces 13 101 7 [1,0,5,0,0,0,2,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12628
  decide +kernel

theorem step27582 : Forces 13 101 9 [1,0,5,0,0,0,2,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step111926 : Forces 13 101 11 [1,8,5,0,0,0,2,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step111927 : Forces 13 101 11 [1,8,5,10,0,0,2,0,6,0,4,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step179622 : Forces 13 101 12 [1,8,5,0,10,0,2,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179623 : Forces 13 101 12 [1,8,5,11,10,0,2,0,6,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step179624 : Forces 13 101 12 [1,8,5,0,10,11,2,0,6,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179625 : Forces 13 101 12 [1,8,5,0,10,0,2,11,6,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179626 : Forces 13 101 12 [1,8,5,0,10,0,2,0,6,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111928 : Forces 13 101 11 [1,8,5,0,10,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step179622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179623⟩, True.intro⟩, step179624⟩, True.intro⟩, step179625⟩, True.intro⟩, step179626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111929 : Forces 13 101 11 [1,8,5,0,0,10,2,0,6,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e58a41842082102)] ?_
  decide +kernel

theorem step111930 : Forces 13 101 11 [1,8,5,0,0,0,2,10,6,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xa5287962108),(1,p 0x294a162108)] ?_
  decide +kernel

theorem step111931 : Forces 13 101 11 [1,8,5,0,0,0,2,0,6,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step59483 : Forces 13 101 10 [1,8,5,0,0,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step111926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111927⟩, step111928⟩, step111929⟩, True.intro⟩, step111930⟩, True.intro⟩, step111931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27583 : Forces 13 101 9 [1,8,5,0,0,0,2,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step59483
  decide +kernel

theorem step27584 : Forces 13 101 9 [1,0,5,8,0,0,2,0,6,0,4,3] [] Required := by
  refine priced 10004 [(97,p 0x32629264b41c9a639481ca3162882),(226,p 0x3262925ca41c9a239481ca3162882),(258,p 0x3262924c941c99e294814a3122082),(677,p 0x3262924c941c89e294814a3122082),(258,p 0x325a924c941c89e294814a3122082),(65,p 0x992838f14a50e1882)] ?_
  decide +kernel

theorem step59484 : Forces 13 101 10 [1,0,5,0,8,0,2,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step179627 : Forces 13 101 12 [1,9,5,0,8,0,2,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179628 : Forces 13 101 12 [1,9,5,11,8,0,2,0,6,0,4,3] [] Required := by
  refine priced 10003 [(417,p 0x32629264c41c99262873103986),(833,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step267592 : Forces 13 101 13 [1,9,5,0,8,11,2,0,6,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step267593 : Forces 13 101 13 [1,9,5,12,8,11,2,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step267594 : Forces 13 101 13 [1,9,5,0,8,11,2,12,6,0,4,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step267595 : Forces 13 101 13 [1,9,5,0,8,11,2,0,6,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step179629 : Forces 13 101 12 [1,9,5,0,8,11,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step267592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step267593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step267594⟩, True.intro⟩, step267595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179630 : Forces 13 101 12 [1,9,5,0,8,0,2,11,6,0,4,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931478e41852082902)] ?_
  decide +kernel

theorem step179631 : Forces 13 101 12 [1,9,5,0,8,0,2,0,6,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step111932 : Forces 13 101 11 [1,9,5,0,8,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step179627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179628⟩, True.intro⟩, step179629⟩, True.intro⟩, step179630⟩, True.intro⟩, step179631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59485 : Forces 13 101 10 [1,9,5,0,8,0,2,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step111932
  decide +kernel

theorem step59486 : Forces 13 101 10 [1,0,5,9,8,0,2,0,6,0,4,3] [] Required := by
  refine priced 10002 [(124,p 0x19314932620e4c9314498824c3224082),(299,p 0x19314932620e4c831439881cc3162882),(348,p 0xc98a493250722398a18c4162882),(125,p 0x64c524992838f1cc5162882),(348,p 0x64c524992838f1cc5122082)] ?_
  decide +kernel

theorem step111933 : Forces 13 101 11 [1,0,5,0,8,9,2,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step111934 : Forces 13 101 11 [1,10,5,0,8,9,2,0,6,0,4,3] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step111935 : Forces 13 101 11 [1,0,5,10,8,9,2,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step111936 : Forces 13 101 11 [1,0,5,0,8,9,2,10,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step111937 : Forces 13 101 11 [1,0,5,0,8,9,2,0,6,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step59487 : Forces 13 101 10 [1,0,5,0,8,9,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step111933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step111934⟩, True.intro⟩, step111935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111936⟩, True.intro⟩, step111937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59488 : Forces 13 101 10 [1,0,5,0,8,0,2,9,6,0,4,3] [] Required := by
  refine priced 10000 [(385,p 0x19314918a40c51c99262911c83162882),(384,p 0x19314918a40c51c990628f1883162882),(385,p 0x2d4a10630910830e1882)] ?_
  decide +kernel

theorem step59489 : Forces 13 101 10 [1,0,5,0,8,0,2,0,6,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step27585 : Forces 13 101 9 [1,0,5,0,8,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step59484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step59485⟩, True.intro⟩, step59486⟩, True.intro⟩, step59487⟩, True.intro⟩, step59488⟩, True.intro⟩, step59489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27586 : Forces 13 101 9 [1,0,5,0,0,8,2,0,6,0,4,3] [] Required := by
  refine priced 10001 [(192,p 0x3262924c941c4a0c44f1483122082),(962,p 0x3262924c941c4a0c3cd1483122082),(192,p 0x3262924c941c420c3cb10830e1882),(385,p 0x325a924c941c420c3cb10830e1882),(384,p 0x14a50a1082)] ?_
  decide +kernel

theorem step27587 : Forces 13 101 9 [1,0,5,0,0,0,2,8,6,0,4,3] [] Required := by
  refine priced 10004 [(577,p 0x326292314818a3934cf1c83162882),(385,p 0x326292294814a39344b1483122082),(192,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step27588 : Forces 13 101 9 [1,0,5,0,0,0,2,0,6,8,4,3] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step12629 : Forces 13 101 8 [1,0,5,0,0,0,2,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step27582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step27583⟩, True.intro⟩, step27584⟩, step27585⟩, step27586⟩, True.intro⟩, step27587⟩, True.intro⟩, step27588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5697 : Forces 13 101 7 [1,0,5,0,0,0,2,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12629
  decide +kernel

theorem step5698 : Forces 13 101 7 [1,0,5,0,0,0,2,0,0,6,4,3] [] Required := by
  refine priced 10000 [(392,p 0x32c98839344f1c83162882),(294,p 0x3299283913cb1483122082),(294,p 0x3299283913cb14830e1882),(393,p 0x2a890838f3cb10830e1882),(588,p 0x26890838f2c910830e1882)] ?_
  decide +kernel

theorem step2155 : Forces 13 101 6 [1,0,5,0,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step5691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5692⟩, True.intro⟩, step5693⟩, step5694⟩, step5695⟩, True.intro⟩, step5696⟩, step5697⟩, step5698⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
