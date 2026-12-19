import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35573 : Forces 13 101 9 [1,4,7,0,3,0,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step35574 : Forces 13 101 9 [1,4,7,8,3,0,0,0,6,0,0,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step35575 : Forces 13 101 9 [1,4,7,0,3,8,0,0,6,0,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step75609 : Forces 13 101 10 [1,4,7,0,3,0,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75610 : Forces 13 101 10 [1,4,7,9,3,0,8,0,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75611 : Forces 13 101 10 [1,4,7,0,3,9,8,0,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step75612 : Forces 13 101 10 [1,4,7,0,3,0,8,9,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48b520528e4c931468a41852082902),(1,p 0x62d6)] ?_
  decide +kernel

theorem step135574 : Forces 13 101 11 [1,4,7,0,3,0,8,0,6,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135575 : Forces 13 101 11 [1,4,7,10,3,0,8,0,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step135576 : Forces 13 101 11 [1,4,7,0,3,10,8,0,6,9,0,2] [] Required := by
  refine priced 9998 [(263,p 0x19316a18b499290712830841478c41862083102),(263,p 0x19316a18b495290712830841478c41862083102),(263,p 0x19316a18b495290712830841468c41862083102),(2369,p 0xc5ac4210)] ?_
  decide +kernel

theorem step135577 : Forces 13 101 11 [1,4,7,0,3,0,8,10,6,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135578 : Forces 13 101 11 [1,4,7,0,3,0,8,0,6,9,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75613 : Forces 13 101 10 [1,4,7,0,3,0,8,0,6,9,0,2] [] Required := by
  refine splitGap ?_ step135574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135575⟩, True.intro⟩, step135576⟩, True.intro⟩, step135577⟩, True.intro⟩, True.intro⟩, step135578⟩, True.intro⟩
  decide +kernel

theorem step75614 : Forces 13 101 10 [1,4,7,0,3,0,8,0,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35576 : Forces 13 101 9 [1,4,7,0,3,0,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step75609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75610⟩, True.intro⟩, step75611⟩, True.intro⟩, step75612⟩, True.intro⟩, step75613⟩, step75614⟩, True.intro⟩
  decide +kernel

theorem step75615 : Forces 13 101 10 [1,4,7,0,3,0,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a4134c831478a41852082902),(1,p 0x32c98a49344731468841842082102),(1,p 0xc98a5113c63142908)] ?_
  decide +kernel

theorem step75616 : Forces 13 101 10 [1,4,7,9,3,0,0,8,6,0,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75617 : Forces 13 101 10 [1,4,7,0,3,9,0,8,6,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step75618 : Forces 13 101 10 [1,4,7,0,3,0,9,8,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48b520528e4c931468a41852082902),(1,p 0x62d6)] ?_
  decide +kernel

theorem step75619 : Forces 13 101 10 [1,4,7,0,3,0,0,8,6,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75620 : Forces 13 101 10 [1,4,7,0,3,0,0,8,6,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35577 : Forces 13 101 9 [1,4,7,0,3,0,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step75615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75616⟩, True.intro⟩, step75617⟩, step75618⟩, True.intro⟩, True.intro⟩, step75619⟩, step75620⟩, True.intro⟩
  decide +kernel

theorem step75621 : Forces 13 101 10 [1,4,7,0,3,0,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831478a41852082902),(1,p 0x64c5a862d24d344731468841842082102),(1,p 0x3262d44d13c63142908)] ?_
  decide +kernel

theorem step75622 : Forces 13 101 10 [1,4,7,9,3,0,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75623 : Forces 13 101 10 [1,4,7,0,3,9,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step135579 : Forces 13 101 11 [1,4,7,0,3,0,9,0,6,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135580 : Forces 13 101 11 [1,4,7,10,3,0,9,0,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step135581 : Forces 13 101 11 [1,4,7,0,3,10,9,0,6,8,0,2] [] Required := by
  refine priced 9998 [(263,p 0x19316a18b499290712830841478c41862083102),(263,p 0x19316a18b495290712830841478c41862083102),(263,p 0x19316a18b495290712830841468c41862083102),(2369,p 0xc5ac4210)] ?_
  decide +kernel

theorem step135582 : Forces 13 101 11 [1,4,7,0,3,0,9,10,6,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135583 : Forces 13 101 11 [1,4,7,0,3,0,9,0,6,8,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step75624 : Forces 13 101 10 [1,4,7,0,3,0,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step135579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135580⟩, True.intro⟩, step135581⟩, True.intro⟩, step135582⟩, True.intro⟩, True.intro⟩, step135583⟩, True.intro⟩
  decide +kernel

theorem step75625 : Forces 13 101 10 [1,4,7,0,3,0,0,9,6,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d4316918b41544831468a41852082902),(278,p 0xc5ac89a318a),(278,p 0xc5ac79a318a),(277,p 0x79a318a),(278,p 0x1a318a)] ?_
  decide +kernel

theorem step75626 : Forces 13 101 10 [1,4,7,0,3,0,0,0,6,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step35578 : Forces 13 101 9 [1,4,7,0,3,0,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step75621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75622⟩, True.intro⟩, step75623⟩, step75624⟩, step75625⟩, True.intro⟩, True.intro⟩, step75626⟩, True.intro⟩
  decide +kernel

theorem step75627 : Forces 13 101 10 [1,4,7,0,3,0,0,0,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step75628 : Forces 13 101 10 [1,4,7,9,3,0,0,0,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step75629 : Forces 13 101 10 [1,4,7,0,3,9,0,0,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step377928 : Forces 13 101 14 [1,4,7,0,3,0,9,0,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step377929 : Forces 13 101 14 [1,4,7,13,3,0,9,0,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step418737 : Forces 13 101 15 [1,4,7,0,3,13,9,0,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step418738 : Forces 13 101 15 [1,4,7,14,3,13,9,0,6,0,8,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step438693 : Forces 13 101 16 [1,4,7,0,3,13,9,14,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438694 : Forces 13 101 16 [1,4,7,15,3,13,9,14,6,0,8,2] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step438695 : Forces 13 101 16 [1,4,7,0,3,13,9,14,6,15,8,2] [] Required := by
  refine collision 4 7 9 12 25 ?_
  decide +kernel

theorem step418739 : Forces 13 101 15 [1,4,7,0,3,13,9,14,6,0,8,2] [] Required := by
  refine splitGap ?_ step438693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418740 : Forces 13 101 15 [1,4,7,0,3,13,9,0,6,14,8,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step377930 : Forces 13 101 14 [1,4,7,0,3,13,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step418737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418739⟩, True.intro⟩, step418740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418741 : Forces 13 101 15 [1,4,7,0,3,0,9,13,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418742 : Forces 13 101 15 [1,4,7,14,3,0,9,13,6,0,8,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step438696 : Forces 13 101 16 [1,4,7,0,3,14,9,13,6,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438697 : Forces 13 101 16 [1,4,7,15,3,14,9,13,6,0,8,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step438698 : Forces 13 101 16 [1,4,7,0,3,14,9,13,6,15,8,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step418743 : Forces 13 101 15 [1,4,7,0,3,14,9,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step438696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418744 : Forces 13 101 15 [1,4,7,0,3,0,9,13,6,14,8,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step377931 : Forces 13 101 14 [1,4,7,0,3,0,9,13,6,0,8,2] [] Required := by
  refine splitGap ?_ step418741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418742⟩, True.intro⟩, step418743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377932 : Forces 13 101 14 [1,4,7,0,3,0,9,0,6,13,8,2] [] Required := by
  refine priced 10000 [(1111,p 0x2a4a0e3c731468a41852082902),(4445,p 0x8420318c)] ?_
  decide +kernel

theorem step304887 : Forces 13 101 13 [1,4,7,0,3,0,9,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step377928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377929⟩, True.intro⟩, step377930⟩, True.intro⟩, step377931⟩, True.intro⟩, step377932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212258 : Forces 13 101 12 [1,4,7,0,3,0,9,0,6,0,8,2] [] Required := by
  refine advance 0 3 ?_ step304887
  decide +kernel

theorem step135584 : Forces 13 101 11 [1,4,7,0,3,0,9,0,6,0,8,2] [] Required := by
  refine advance 1 3 ?_ step212258
  decide +kernel

theorem step75630 : Forces 13 101 10 [1,4,7,0,3,0,9,0,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135584
  decide +kernel

theorem step75631 : Forces 13 101 10 [1,4,7,0,3,0,0,9,6,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x19314914a41344731468a41852082902),(1,p 0x14a50f3463142108),(2,p 0x294a1e318c),(1,p 0x39ce)] ?_
  decide +kernel

theorem step75632 : Forces 13 101 10 [1,4,7,0,3,0,0,0,6,9,8,2] [] Required := by
  refine priced 10002 [(556,p 0x5533c731458a41852082902),(2222,p 0x4d13c63142908),(555,p 0x44f3463142908)] ?_
  decide +kernel

theorem step35579 : Forces 13 101 9 [1,4,7,0,3,0,0,0,6,0,8,2] [] Required := by
  refine splitGap ?_ step75627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75628⟩, True.intro⟩, step75629⟩, step75630⟩, step75631⟩, True.intro⟩, step75632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15865 : Forces 13 101 8 [1,4,7,0,3,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step35573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35574⟩, True.intro⟩, step35575⟩, step35576⟩, step35577⟩, True.intro⟩, step35578⟩, step35579⟩, True.intro⟩
  decide +kernel

theorem step35580 : Forces 13 101 9 [1,4,0,7,3,0,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831439882c518828c2),(1,p 0xcb262924d3447314318824418820c2),(1,p 0x19314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step35581 : Forces 13 101 9 [1,4,8,7,3,0,0,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step35582 : Forces 13 101 9 [1,4,0,7,3,8,0,0,6,0,0,2] [] Required := by
  refine priced 10001 [(526,p 0x659314932a92730939441c834618830c2),(527,p 0x65931492a990730739439c82c418820c2),(1052,p 0x325294)] ?_
  decide +kernel

theorem step35583 : Forces 13 101 9 [1,4,0,7,3,0,8,0,6,0,0,2] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step35584 : Forces 13 101 9 [1,4,0,7,3,0,0,8,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step35585 : Forces 13 101 9 [1,4,0,7,3,0,0,0,6,8,0,2] [] Required := by
  refine priced 10000 [(864,p 0x64c5a862d265544831439882c518828c2),(247,p 0x64c5a862d25533c731439882c518828c2),(124,p 0x192d6a2279a318a),(617,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step35586 : Forces 13 101 9 [1,4,0,7,3,0,0,0,6,0,8,2] [] Required := by
  refine collision 3 5 10 12 10 ?_
  decide +kernel

theorem step15866 : Forces 13 101 8 [1,4,0,7,3,0,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step35580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35581⟩, True.intro⟩, True.intro⟩, step35582⟩, step35583⟩, step35584⟩, True.intro⟩, step35585⟩, step35586⟩, True.intro⟩
  decide +kernel

theorem step35587 : Forces 13 101 9 [1,4,0,0,3,7,0,0,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step35588 : Forces 13 101 9 [1,4,8,0,3,7,0,0,6,0,0,2] [] Required := by
  refine priced 10001 [(661,p 0x659314932a92730939478c41862083102),(86,p 0x65931492a990730739478c41862083102),(29,p 0x65931492a88e730739468c41852082902),(575,p 0x65529492239ce),(862,p 0x19294a2239ce),(574,p 0x64a52839ce)] ?_
  decide +kernel

theorem step35589 : Forces 13 101 9 [1,4,0,8,3,7,0,0,6,0,0,2] [] Required := by
  refine priced 10001 [(526,p 0x659314932a92730939441c834618830c2),(527,p 0x65931492a990730739439c82c418820c2),(1052,p 0x325294)] ?_
  decide +kernel

theorem step75633 : Forces 13 101 10 [1,4,0,0,3,7,8,0,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step75634 : Forces 13 101 10 [1,4,9,0,3,7,8,0,6,0,0,2] [] Required := by
  refine priced 9999 [(714,p 0x32c98a497290712830941478e41862083102),(1429,p 0x64a5284210),(714,p 0x5ca5284210),(1429,p 0x2e5294)] ?_
  decide +kernel

theorem step75635 : Forces 13 101 10 [1,4,0,9,3,7,8,0,6,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c24418820c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step75636 : Forces 13 101 10 [1,4,0,0,3,7,8,9,6,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step75637 : Forces 13 101 10 [1,4,0,0,3,7,8,0,6,9,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step304888 : Forces 13 101 13 [1,4,0,0,3,7,8,0,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step377933 : Forces 13 101 14 [1,4,12,0,3,7,8,0,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step377934 : Forces 13 101 14 [1,4,12,13,3,7,8,0,6,0,9,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step418745 : Forces 13 101 15 [1,4,12,0,3,7,8,13,6,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step418746 : Forces 13 101 15 [1,4,12,14,3,7,8,13,6,0,9,2] [] Required := by
  refine collision 0 5 5 9 34 ?_
  decide +kernel

theorem step418747 : Forces 13 101 15 [1,4,12,0,3,7,8,13,6,14,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step377935 : Forces 13 101 14 [1,4,12,0,3,7,8,13,6,0,9,2] [] Required := by
  refine splitGap ?_ step418745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418748 : Forces 13 101 15 [1,4,12,0,3,7,8,0,6,13,9,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step418749 : Forces 13 101 15 [1,4,12,14,3,7,8,0,6,13,9,2] [] Required := by
  refine collision 3 6 9 12 24 ?_
  decide +kernel

theorem step418750 : Forces 13 101 15 [1,4,12,0,3,7,8,14,6,13,9,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step377936 : Forces 13 101 14 [1,4,12,0,3,7,8,0,6,13,9,2] [] Required := by
  refine splitGap ?_ step418748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304889 : Forces 13 101 13 [1,4,12,0,3,7,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step377933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377934⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377935⟩, True.intro⟩, step377936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304890 : Forces 13 101 13 [1,4,0,12,3,7,8,0,6,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step304891 : Forces 13 101 13 [1,4,0,0,3,7,8,12,6,0,9,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step304892 : Forces 13 101 13 [1,4,0,0,3,7,8,0,6,12,9,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step212259 : Forces 13 101 12 [1,4,0,0,3,7,8,0,6,0,9,2] [] Required := by
  refine splitGap ?_ step304888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304889⟩, step304890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304891⟩, True.intro⟩, step304892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135585 : Forces 13 101 11 [1,4,0,0,3,7,8,0,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step212259
  decide +kernel

theorem step75638 : Forces 13 101 10 [1,4,0,0,3,7,8,0,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step135585
  decide +kernel

theorem step35590 : Forces 13 101 9 [1,4,0,0,3,7,8,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step75633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75634⟩, step75635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75636⟩, True.intro⟩, step75637⟩, step75638⟩, True.intro⟩
  decide +kernel

theorem step75639 : Forces 13 101 10 [1,4,0,0,3,7,0,8,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step75640 : Forces 13 101 10 [1,4,9,0,3,7,0,8,6,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step75641 : Forces 13 101 10 [1,4,0,9,3,7,0,8,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step75642 : Forces 13 101 10 [1,4,0,0,3,7,9,8,6,0,0,2] [] Required := by
  refine priced 10000 [(294,p 0xcb26292314814a38f34518828c2),(294,p 0x659314916a40f2c518828c2),(294,p 0x659314916a40d2c518828c2),(589,p 0x32c94a48b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step75643 : Forces 13 101 10 [1,4,0,0,3,7,0,8,6,9,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4316918b41524e612728d34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step304893 : Forces 13 101 13 [1,4,0,0,3,7,0,8,6,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step377937 : Forces 13 101 14 [1,4,12,0,3,7,0,8,6,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step377938 : Forces 13 101 14 [1,4,12,13,3,7,0,8,6,0,9,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step377939 : Forces 13 101 14 [1,4,12,0,3,7,13,8,6,0,9,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902),(1,p 0x5294)] ?_
  decide +kernel

theorem step438699 : Forces 13 101 16 [1,4,12,0,3,7,0,8,6,13,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438700 : Forces 13 101 16 [1,4,12,15,3,7,0,8,6,13,9,2] [] Required := by
  refine collision 2 5 8 12 30 ?_
  decide +kernel

theorem step438701 : Forces 13 101 16 [1,4,12,0,3,7,15,8,6,13,9,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step418751 : Forces 13 101 15 [1,4,12,0,3,7,0,8,6,13,9,2] [] Required := by
  refine splitGap ?_ step438699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438700⟩, True.intro⟩, True.intro⟩, step438701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377940 : Forces 13 101 14 [1,4,12,0,3,7,0,8,6,13,9,2] [] Required := by
  refine advance 7 9 ?_ step418751
  decide +kernel

theorem step304894 : Forces 13 101 13 [1,4,12,0,3,7,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step377937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step377938⟩, True.intro⟩, True.intro⟩, step377939⟩, True.intro⟩, True.intro⟩, step377940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304895 : Forces 13 101 13 [1,4,0,12,3,7,0,8,6,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step304896 : Forces 13 101 13 [1,4,0,0,3,7,12,8,6,0,9,2] [] Required := by
  refine priced 11 [(1,p 0x326292314814a38f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step377941 : Forces 13 101 14 [1,4,0,0,3,7,0,8,6,12,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step377942 : Forces 13 101 14 [1,4,13,0,3,7,0,8,6,12,9,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step377943 : Forces 13 101 14 [1,4,0,13,3,7,0,8,6,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step377944 : Forces 13 101 14 [1,4,0,0,3,7,13,8,6,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step304897 : Forces 13 101 13 [1,4,0,0,3,7,0,8,6,12,9,2] [] Required := by
  refine splitGap ?_ step377941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377942⟩, step377943⟩, True.intro⟩, True.intro⟩, step377944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212260 : Forces 13 101 12 [1,4,0,0,3,7,0,8,6,0,9,2] [] Required := by
  refine splitGap ?_ step304893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304894⟩, step304895⟩, True.intro⟩, True.intro⟩, step304896⟩, True.intro⟩, True.intro⟩, step304897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135586 : Forces 13 101 11 [1,4,0,0,3,7,0,8,6,0,9,2] [] Required := by
  refine advance 10 12 ?_ step212260
  decide +kernel

theorem step75644 : Forces 13 101 10 [1,4,0,0,3,7,0,8,6,0,9,2] [] Required := by
  refine advance 4 6 ?_ step135586
  decide +kernel

theorem step35591 : Forces 13 101 9 [1,4,0,0,3,7,0,8,6,0,0,2] [] Required := by
  refine splitGap ?_ step75639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75640⟩, step75641⟩, True.intro⟩, True.intro⟩, step75642⟩, True.intro⟩, True.intro⟩, step75643⟩, step75644⟩, True.intro⟩
  decide +kernel

theorem step75645 : Forces 13 101 10 [1,4,0,0,3,7,0,0,6,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step75646 : Forces 13 101 10 [1,4,9,0,3,7,0,0,6,8,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step75647 : Forces 13 101 10 [1,4,0,9,3,7,0,0,6,8,0,2] [] Required := by
  refine priced 10002 [(455,p 0x3262d4316932a92730939439c834618830c2),(454,p 0x3262d431692a990730739439c834518828c2),(1818,p 0x316b2239ce)] ?_
  decide +kernel

theorem step212261 : Forces 13 101 12 [1,4,0,0,3,7,9,0,6,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step212262 : Forces 13 101 12 [1,4,11,0,3,7,9,0,6,8,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step212263 : Forces 13 101 12 [1,4,0,11,3,7,9,0,6,8,0,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step212264 : Forces 13 101 12 [1,4,0,0,3,7,9,11,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step212265 : Forces 13 101 12 [1,4,0,0,3,7,9,0,6,8,11,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step135587 : Forces 13 101 11 [1,4,0,0,3,7,9,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step212261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212262⟩, step212263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212264⟩, True.intro⟩, True.intro⟩, step212265⟩, True.intro⟩
  decide +kernel

theorem step75648 : Forces 13 101 10 [1,4,0,0,3,7,9,0,6,8,0,2] [] Required := by
  refine advance 4 6 ?_ step135587
  decide +kernel

theorem step75649 : Forces 13 101 10 [1,4,0,0,3,7,0,9,6,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4316918b41524e612728d34518828c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step75650 : Forces 13 101 10 [1,4,0,0,3,7,0,0,6,8,9,2] [] Required := by
  refine priced 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] ?_
  decide +kernel

theorem step35592 : Forces 13 101 9 [1,4,0,0,3,7,0,0,6,8,0,2] [] Required := by
  refine splitGap ?_ step75645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75646⟩, step75647⟩, True.intro⟩, True.intro⟩, step75648⟩, step75649⟩, True.intro⟩, True.intro⟩, step75650⟩, True.intro⟩
  decide +kernel

theorem step35593 : Forces 13 101 9 [1,4,0,0,3,7,0,0,6,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step15867 : Forces 13 101 8 [1,4,0,0,3,7,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step35587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35588⟩, step35589⟩, True.intro⟩, True.intro⟩, step35590⟩, step35591⟩, True.intro⟩, step35592⟩, step35593⟩, True.intro⟩
  decide +kernel

end Pure13L101
