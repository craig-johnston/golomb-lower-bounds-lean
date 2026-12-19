import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step86312 : Forces 13 101 10 [1,7,4,0,6,0,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step86313 : Forces 13 101 10 [1,7,4,9,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step86314 : Forces 13 101 10 [1,7,4,0,6,9,0,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step147603 : Forces 13 101 11 [1,7,4,0,6,0,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step147604 : Forces 13 101 11 [1,7,4,10,6,0,9,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step147605 : Forces 13 101 11 [1,7,4,0,6,10,9,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step387589 : Forces 13 101 14 [1,7,4,0,6,0,9,10,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step387590 : Forces 13 101 14 [1,7,4,13,6,0,9,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387591 : Forces 13 101 14 [1,7,4,0,6,13,9,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step424419 : Forces 13 101 15 [1,7,4,0,6,0,9,10,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424420 : Forces 13 101 15 [1,7,4,14,6,0,9,10,13,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step424421 : Forces 13 101 15 [1,7,4,0,6,14,9,10,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step424422 : Forces 13 101 15 [1,7,4,0,6,0,9,10,13,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step387592 : Forces 13 101 14 [1,7,4,0,6,0,9,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step424419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424420⟩, True.intro⟩, step424421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387593 : Forces 13 101 14 [1,7,4,0,6,0,9,10,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step318669 : Forces 13 101 13 [1,7,4,0,6,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step387589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387590⟩, True.intro⟩, step387591⟩, True.intro⟩, True.intro⟩, step387592⟩, step387593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225523 : Forces 13 101 12 [1,7,4,0,6,0,9,10,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318669
  decide +kernel

theorem step147606 : Forces 13 101 11 [1,7,4,0,6,0,9,10,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225523
  decide +kernel

theorem step387594 : Forces 13 101 14 [1,7,4,0,6,0,9,0,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step387595 : Forces 13 101 14 [1,7,4,13,6,0,9,0,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step424423 : Forces 13 101 15 [1,7,4,0,6,13,9,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424424 : Forces 13 101 15 [1,7,4,14,6,13,9,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step441439 : Forces 13 101 16 [1,7,4,0,6,13,9,14,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441440 : Forces 13 101 16 [1,7,4,15,6,13,9,14,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 33 ?_
  decide +kernel

theorem step441441 : Forces 13 101 16 [1,7,4,0,6,13,9,14,10,15,3,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step424425 : Forces 13 101 15 [1,7,4,0,6,13,9,14,10,0,3,2] [] Required := by
  refine splitGap ?_ step441439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424426 : Forces 13 101 15 [1,7,4,0,6,13,9,0,10,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step387596 : Forces 13 101 14 [1,7,4,0,6,13,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step424423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424425⟩, True.intro⟩, step424426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424427 : Forces 13 101 15 [1,7,4,0,6,0,9,13,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424428 : Forces 13 101 15 [1,7,4,14,6,0,9,13,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step424429 : Forces 13 101 15 [1,7,4,0,6,14,9,13,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step424430 : Forces 13 101 15 [1,7,4,0,6,0,9,13,10,14,3,2] [] Required := by
  refine priced 8 [(1,p 0x3c731458a41852082902)] ?_
  decide +kernel

theorem step387597 : Forces 13 101 14 [1,7,4,0,6,0,9,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step424427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424428⟩, True.intro⟩, step424429⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387598 : Forces 13 101 14 [1,7,4,0,6,0,9,0,10,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step318670 : Forces 13 101 13 [1,7,4,0,6,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step387594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387595⟩, True.intro⟩, step387596⟩, True.intro⟩, step387597⟩, True.intro⟩, step387598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225524 : Forces 13 101 12 [1,7,4,0,6,0,9,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318670
  decide +kernel

theorem step147607 : Forces 13 101 11 [1,7,4,0,6,0,9,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225524
  decide +kernel

theorem step147608 : Forces 13 101 11 [1,7,4,0,6,0,9,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step86315 : Forces 13 101 10 [1,7,4,0,6,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step147603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147604⟩, True.intro⟩, step147605⟩, True.intro⟩, step147606⟩, step147607⟩, step147608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147609 : Forces 13 101 11 [1,7,4,0,6,0,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step147610 : Forces 13 101 11 [1,7,4,10,6,0,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step147611 : Forces 13 101 11 [1,7,4,0,6,10,0,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step387599 : Forces 13 101 14 [1,7,4,0,6,0,10,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step387600 : Forces 13 101 14 [1,7,4,13,6,0,10,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step387601 : Forces 13 101 14 [1,7,4,0,6,13,10,9,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step424431 : Forces 13 101 15 [1,7,4,0,6,0,10,9,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424432 : Forces 13 101 15 [1,7,4,14,6,0,10,9,13,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step441442 : Forces 13 101 16 [1,7,4,0,6,14,10,9,13,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441443 : Forces 13 101 16 [1,7,4,15,6,14,10,9,13,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step441444 : Forces 13 101 16 [1,7,4,0,6,14,10,9,13,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424433 : Forces 13 101 15 [1,7,4,0,6,14,10,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step441442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424434 : Forces 13 101 15 [1,7,4,0,6,0,10,9,13,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step387602 : Forces 13 101 14 [1,7,4,0,6,0,10,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step424431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424432⟩, True.intro⟩, step424433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387603 : Forces 13 101 14 [1,7,4,0,6,0,10,9,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step318671 : Forces 13 101 13 [1,7,4,0,6,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step387599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387600⟩, True.intro⟩, step387601⟩, True.intro⟩, True.intro⟩, step387602⟩, step387603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225525 : Forces 13 101 12 [1,7,4,0,6,0,10,9,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318671
  decide +kernel

theorem step147612 : Forces 13 101 11 [1,7,4,0,6,0,10,9,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225525
  decide +kernel

theorem step387604 : Forces 13 101 14 [1,7,4,0,6,0,0,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step387605 : Forces 13 101 14 [1,7,4,13,6,0,0,9,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step387606 : Forces 13 101 14 [1,7,4,0,6,13,0,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step424435 : Forces 13 101 15 [1,7,4,0,6,0,13,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424436 : Forces 13 101 15 [1,7,4,14,6,0,13,9,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step441445 : Forces 13 101 16 [1,7,4,0,6,14,13,9,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441446 : Forces 13 101 16 [1,7,4,15,6,14,13,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step441447 : Forces 13 101 16 [1,7,4,0,6,14,13,9,10,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424437 : Forces 13 101 15 [1,7,4,0,6,14,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step441445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424438 : Forces 13 101 15 [1,7,4,0,6,0,13,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step387607 : Forces 13 101 14 [1,7,4,0,6,0,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step424435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424436⟩, True.intro⟩, step424437⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387608 : Forces 13 101 14 [1,7,4,0,6,0,0,9,10,13,3,2] [] Required := by
  refine priced 3 [(1,p 0x44d18c5162106)] ?_
  decide +kernel

theorem step318672 : Forces 13 101 13 [1,7,4,0,6,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step387604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387605⟩, True.intro⟩, step387606⟩, step387607⟩, True.intro⟩, True.intro⟩, step387608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225526 : Forces 13 101 12 [1,7,4,0,6,0,0,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318672
  decide +kernel

theorem step147613 : Forces 13 101 11 [1,7,4,0,6,0,0,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225526
  decide +kernel

theorem step147614 : Forces 13 101 11 [1,7,4,0,6,0,0,9,0,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a4a5044d18c5162106),(1666,p 0xa9294113463142108),(3334,p 0x3c63182108)] ?_
  decide +kernel

theorem step86316 : Forces 13 101 10 [1,7,4,0,6,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147610⟩, True.intro⟩, step147611⟩, step147612⟩, True.intro⟩, step147613⟩, step147614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147615 : Forces 13 101 11 [1,7,4,0,6,0,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step147616 : Forces 13 101 11 [1,7,4,10,6,0,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step147617 : Forces 13 101 11 [1,7,4,0,6,10,0,0,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step387609 : Forces 13 101 14 [1,7,4,0,6,0,10,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step387610 : Forces 13 101 14 [1,7,4,13,6,0,10,0,9,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step387611 : Forces 13 101 14 [1,7,4,0,6,13,10,0,9,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c841c58a41842082102)] ?_
  decide +kernel

theorem step424439 : Forces 13 101 15 [1,7,4,0,6,0,10,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424440 : Forces 13 101 15 [1,7,4,14,6,0,10,13,9,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step441448 : Forces 13 101 16 [1,7,4,0,6,14,10,13,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441449 : Forces 13 101 16 [1,7,4,15,6,14,10,13,9,0,3,2] [] Required := by
  refine collision 1 5 6 9 32 ?_
  decide +kernel

theorem step441450 : Forces 13 101 16 [1,7,4,0,6,14,10,13,9,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424441 : Forces 13 101 15 [1,7,4,0,6,14,10,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step441448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441449⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424442 : Forces 13 101 15 [1,7,4,0,6,0,10,13,9,14,3,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step387612 : Forces 13 101 14 [1,7,4,0,6,0,10,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step424439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424440⟩, True.intro⟩, step424441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387613 : Forces 13 101 14 [1,7,4,0,6,0,10,0,9,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step318673 : Forces 13 101 13 [1,7,4,0,6,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step387609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387610⟩, True.intro⟩, step387611⟩, True.intro⟩, step387612⟩, True.intro⟩, step387613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225527 : Forces 13 101 12 [1,7,4,0,6,0,10,0,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318673
  decide +kernel

theorem step147618 : Forces 13 101 11 [1,7,4,0,6,0,10,0,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225527
  decide +kernel

theorem step387614 : Forces 13 101 14 [1,7,4,0,6,0,0,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step387615 : Forces 13 101 14 [1,7,4,13,6,0,0,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step387616 : Forces 13 101 14 [1,7,4,0,6,13,0,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step424443 : Forces 13 101 15 [1,7,4,0,6,0,13,10,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424444 : Forces 13 101 15 [1,7,4,14,6,0,13,10,9,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step441451 : Forces 13 101 16 [1,7,4,0,6,14,13,10,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441452 : Forces 13 101 16 [1,7,4,15,6,14,13,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step441453 : Forces 13 101 16 [1,7,4,0,6,14,13,10,9,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424445 : Forces 13 101 15 [1,7,4,0,6,14,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step441451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424446 : Forces 13 101 15 [1,7,4,0,6,0,13,10,9,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step387617 : Forces 13 101 14 [1,7,4,0,6,0,13,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step424443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424444⟩, True.intro⟩, step424445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387618 : Forces 13 101 14 [1,7,4,0,6,0,0,10,9,13,3,2] [] Required := by
  refine priced 3 [(1,p 0x44d18c5162106)] ?_
  decide +kernel

theorem step318674 : Forces 13 101 13 [1,7,4,0,6,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step387614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387615⟩, True.intro⟩, step387616⟩, step387617⟩, True.intro⟩, True.intro⟩, step387618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225528 : Forces 13 101 12 [1,7,4,0,6,0,0,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318674
  decide +kernel

theorem step147619 : Forces 13 101 11 [1,7,4,0,6,0,0,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225528
  decide +kernel

theorem step147620 : Forces 13 101 11 [1,7,4,0,6,0,0,0,9,10,3,2] [] Required := by
  refine priced 9999 [(175,p 0x6513c731468c41852082902),(176,p 0x6513c631468c41852082902),(175,p 0x4d13c631468a41852082902),(2456,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step86317 : Forces 13 101 10 [1,7,4,0,6,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step147615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147616⟩, True.intro⟩, step147617⟩, step147618⟩, step147619⟩, True.intro⟩, step147620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86318 : Forces 13 101 10 [1,7,4,0,6,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step41836 : Forces 13 101 9 [1,7,4,0,6,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86313⟩, True.intro⟩, step86314⟩, step86315⟩, step86316⟩, step86317⟩, step86318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19026 : Forces 13 101 8 [1,7,4,0,6,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41836
  decide +kernel

theorem step19027 : Forces 13 101 8 [1,0,4,7,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x6596594c8314418820c3162882),(162,p 0x65965544831439881cc3162882),(887,p 0x659553447314318818c3162882),(80,p 0x65345118c60e1882)] ?_
  decide +kernel

theorem step41837 : Forces 13 101 9 [1,0,4,0,6,7,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step41838 : Forces 13 101 9 [1,8,4,0,6,7,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step41839 : Forces 13 101 9 [1,0,4,8,6,7,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step86319 : Forces 13 101 10 [1,0,4,0,6,7,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step86320 : Forces 13 101 10 [1,9,4,0,6,7,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step86321 : Forces 13 101 10 [1,0,4,9,6,7,8,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step147621 : Forces 13 101 11 [1,0,4,0,6,7,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step147622 : Forces 13 101 11 [1,10,4,0,6,7,8,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147623 : Forces 13 101 11 [1,0,4,10,6,7,8,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step225529 : Forces 13 101 12 [1,0,4,0,6,7,8,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225530 : Forces 13 101 12 [1,11,4,0,6,7,8,9,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225531 : Forces 13 101 12 [1,0,4,11,6,7,8,9,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225532 : Forces 13 101 12 [1,0,4,0,6,7,8,9,10,11,3,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step147624 : Forces 13 101 11 [1,0,4,0,6,7,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step225529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225530⟩, True.intro⟩, step225531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147625 : Forces 13 101 11 [1,0,4,0,6,7,8,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86322 : Forces 13 101 10 [1,0,4,0,6,7,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147622⟩, True.intro⟩, step147623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147624⟩, step147625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147626 : Forces 13 101 11 [1,0,4,0,6,7,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147627 : Forces 13 101 11 [1,10,4,0,6,7,8,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147628 : Forces 13 101 11 [1,0,4,10,6,7,8,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step225533 : Forces 13 101 12 [1,0,4,0,6,7,8,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225534 : Forces 13 101 12 [1,11,4,0,6,7,8,10,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225535 : Forces 13 101 12 [1,0,4,11,6,7,8,10,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step225536 : Forces 13 101 12 [1,0,4,0,6,7,8,10,9,11,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step147629 : Forces 13 101 11 [1,0,4,0,6,7,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step225533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225534⟩, True.intro⟩, step225535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147630 : Forces 13 101 11 [1,0,4,0,6,7,8,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86323 : Forces 13 101 10 [1,0,4,0,6,7,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step147626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147627⟩, True.intro⟩, step147628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147629⟩, True.intro⟩, step147630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86324 : Forces 13 101 10 [1,0,4,0,6,7,8,0,0,9,3,2] [] Required := by
  refine priced 16 [(2,p 0xca6420e210610828d14830e1882),(1,p 0x653210710830b10830e1882),(1,p 0x26890838b10830e1882)] ?_
  decide +kernel

theorem step41840 : Forces 13 101 9 [1,0,4,0,6,7,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86320⟩, True.intro⟩, step86321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86322⟩, step86323⟩, step86324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86325 : Forces 13 101 10 [1,0,4,0,6,7,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step86326 : Forces 13 101 10 [1,9,4,0,6,7,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step86327 : Forces 13 101 10 [1,0,4,9,6,7,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step147631 : Forces 13 101 11 [1,0,4,0,6,7,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step318675 : Forces 13 101 13 [1,10,4,0,6,7,9,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step318676 : Forces 13 101 13 [1,10,4,12,6,7,9,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step450804 : Forces 13 101 19 [1,10,4,0,6,7,9,8,12,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450805 : Forces 13 101 19 [1,10,4,18,6,7,9,8,12,0,3,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step450806 : Forces 13 101 19 [1,10,4,0,6,7,9,8,12,18,3,2] [] Required := by
  refine collision 4 8 8 10 30 ?_
  decide +kernel

theorem step450296 : Forces 13 101 18 [1,10,4,0,6,7,9,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step450804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448329 : Forces 13 101 17 [1,10,4,0,6,7,9,8,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step450296
  decide +kernel

theorem step441454 : Forces 13 101 16 [1,10,4,0,6,7,9,8,12,0,3,2] [] Required := by
  refine advance 5 7 ?_ step448329
  decide +kernel

theorem step424447 : Forces 13 101 15 [1,10,4,0,6,7,9,8,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441454
  decide +kernel

theorem step387619 : Forces 13 101 14 [1,10,4,0,6,7,9,8,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424447
  decide +kernel

theorem step318677 : Forces 13 101 13 [1,10,4,0,6,7,9,8,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387619
  decide +kernel

theorem step318678 : Forces 13 101 13 [1,10,4,0,6,7,9,8,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225537 : Forces 13 101 12 [1,10,4,0,6,7,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step318675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318677⟩, step318678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147632 : Forces 13 101 11 [1,10,4,0,6,7,9,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225537
  decide +kernel

theorem step147633 : Forces 13 101 11 [1,0,4,10,6,7,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step225538 : Forces 13 101 12 [1,0,4,0,6,7,9,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225539 : Forces 13 101 12 [1,11,4,0,6,7,9,8,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step225540 : Forces 13 101 12 [1,0,4,11,6,7,9,8,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225541 : Forces 13 101 12 [1,0,4,0,6,7,9,8,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147634 : Forces 13 101 11 [1,0,4,0,6,7,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step225538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225539⟩, True.intro⟩, step225540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147635 : Forces 13 101 11 [1,0,4,0,6,7,9,8,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86328 : Forces 13 101 10 [1,0,4,0,6,7,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step147631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147632⟩, True.intro⟩, step147633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147634⟩, step147635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147636 : Forces 13 101 11 [1,0,4,0,6,7,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step318679 : Forces 13 101 13 [1,10,4,0,6,7,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318680 : Forces 13 101 13 [1,10,4,12,6,7,0,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448330 : Forces 13 101 17 [1,10,4,0,6,7,12,8,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448331 : Forces 13 101 17 [1,10,4,16,6,7,12,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step448332 : Forces 13 101 17 [1,10,4,0,6,7,12,8,9,16,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step441455 : Forces 13 101 16 [1,10,4,0,6,7,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step448330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424448 : Forces 13 101 15 [1,10,4,0,6,7,12,8,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441455
  decide +kernel

theorem step387620 : Forces 13 101 14 [1,10,4,0,6,7,12,8,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424448
  decide +kernel

theorem step318681 : Forces 13 101 13 [1,10,4,0,6,7,12,8,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387620
  decide +kernel

theorem step318682 : Forces 13 101 13 [1,10,4,0,6,7,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225542 : Forces 13 101 12 [1,10,4,0,6,7,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step318679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318680⟩, True.intro⟩, True.intro⟩, step318681⟩, True.intro⟩, True.intro⟩, step318682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147637 : Forces 13 101 11 [1,10,4,0,6,7,0,8,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225542
  decide +kernel

theorem step147638 : Forces 13 101 11 [1,0,4,10,6,7,0,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step147639 : Forces 13 101 11 [1,0,4,0,6,7,10,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step147640 : Forces 13 101 11 [1,0,4,0,6,7,0,8,9,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86329 : Forces 13 101 10 [1,0,4,0,6,7,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step147636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147637⟩, True.intro⟩, step147638⟩, True.intro⟩, True.intro⟩, step147639⟩, True.intro⟩, True.intro⟩, step147640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147641 : Forces 13 101 11 [1,0,4,0,6,7,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step147642 : Forces 13 101 11 [1,10,4,0,6,7,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step147643 : Forces 13 101 11 [1,0,4,10,6,7,0,8,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step225543 : Forces 13 101 12 [1,0,4,0,6,7,10,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225544 : Forces 13 101 12 [1,11,4,0,6,7,10,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225545 : Forces 13 101 12 [1,0,4,11,6,7,10,8,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step225546 : Forces 13 101 12 [1,0,4,0,6,7,10,8,11,9,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step147644 : Forces 13 101 11 [1,0,4,0,6,7,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step225543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225544⟩, True.intro⟩, step225545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147645 : Forces 13 101 11 [1,0,4,0,6,7,0,8,10,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86330 : Forces 13 101 10 [1,0,4,0,6,7,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step147641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147642⟩, True.intro⟩, step147643⟩, True.intro⟩, True.intro⟩, step147644⟩, True.intro⟩, step147645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41841 : Forces 13 101 9 [1,0,4,0,6,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86326⟩, True.intro⟩, step86327⟩, True.intro⟩, True.intro⟩, step86328⟩, True.intro⟩, step86329⟩, step86330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86331 : Forces 13 101 10 [1,0,4,0,6,7,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step86332 : Forces 13 101 10 [1,9,4,0,6,7,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step86333 : Forces 13 101 10 [1,0,4,9,6,7,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step147646 : Forces 13 101 11 [1,0,4,0,6,7,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step318683 : Forces 13 101 13 [1,10,4,0,6,7,9,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318684 : Forces 13 101 13 [1,10,4,12,6,7,9,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step450297 : Forces 13 101 18 [1,10,4,0,6,7,9,12,8,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450298 : Forces 13 101 18 [1,10,4,17,6,7,9,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step450299 : Forces 13 101 18 [1,10,4,0,6,7,9,12,8,17,3,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step448333 : Forces 13 101 17 [1,10,4,0,6,7,9,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step450297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441456 : Forces 13 101 16 [1,10,4,0,6,7,9,12,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step448333
  decide +kernel

theorem step424449 : Forces 13 101 15 [1,10,4,0,6,7,9,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441456
  decide +kernel

theorem step387621 : Forces 13 101 14 [1,10,4,0,6,7,9,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424449
  decide +kernel

theorem step318685 : Forces 13 101 13 [1,10,4,0,6,7,9,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387621
  decide +kernel

theorem step318686 : Forces 13 101 13 [1,10,4,0,6,7,9,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step225547 : Forces 13 101 12 [1,10,4,0,6,7,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step318683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318685⟩, True.intro⟩, step318686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147647 : Forces 13 101 11 [1,10,4,0,6,7,9,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225547
  decide +kernel

theorem step147648 : Forces 13 101 11 [1,0,4,10,6,7,9,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step225548 : Forces 13 101 12 [1,0,4,0,6,7,9,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225549 : Forces 13 101 12 [1,11,4,0,6,7,9,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step225550 : Forces 13 101 12 [1,0,4,11,6,7,9,10,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step225551 : Forces 13 101 12 [1,0,4,0,6,7,9,10,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147649 : Forces 13 101 11 [1,0,4,0,6,7,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step225548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225549⟩, True.intro⟩, step225550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147650 : Forces 13 101 11 [1,0,4,0,6,7,9,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86334 : Forces 13 101 10 [1,0,4,0,6,7,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step147646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147647⟩, True.intro⟩, step147648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147649⟩, True.intro⟩, step147650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147651 : Forces 13 101 11 [1,0,4,0,6,7,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step318687 : Forces 13 101 13 [1,10,4,0,6,7,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318688 : Forces 13 101 13 [1,10,4,12,6,7,0,9,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448334 : Forces 13 101 17 [1,10,4,0,6,7,12,9,8,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448335 : Forces 13 101 17 [1,10,4,16,6,7,12,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step448336 : Forces 13 101 17 [1,10,4,0,6,7,12,9,8,16,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step441457 : Forces 13 101 16 [1,10,4,0,6,7,12,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step448334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424450 : Forces 13 101 15 [1,10,4,0,6,7,12,9,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441457
  decide +kernel

theorem step387622 : Forces 13 101 14 [1,10,4,0,6,7,12,9,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424450
  decide +kernel

theorem step318689 : Forces 13 101 13 [1,10,4,0,6,7,12,9,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387622
  decide +kernel

theorem step318690 : Forces 13 101 13 [1,10,4,0,6,7,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225552 : Forces 13 101 12 [1,10,4,0,6,7,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step318687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318688⟩, True.intro⟩, True.intro⟩, step318689⟩, True.intro⟩, True.intro⟩, step318690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147652 : Forces 13 101 11 [1,10,4,0,6,7,0,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225552
  decide +kernel

theorem step147653 : Forces 13 101 11 [1,0,4,10,6,7,0,9,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step147654 : Forces 13 101 11 [1,0,4,0,6,7,10,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step147655 : Forces 13 101 11 [1,0,4,0,6,7,0,9,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86335 : Forces 13 101 10 [1,0,4,0,6,7,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step147651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147652⟩, True.intro⟩, step147653⟩, True.intro⟩, True.intro⟩, step147654⟩, True.intro⟩, True.intro⟩, step147655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86336 : Forces 13 101 10 [1,0,4,0,6,7,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step41842 : Forces 13 101 9 [1,0,4,0,6,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86332⟩, True.intro⟩, step86333⟩, True.intro⟩, True.intro⟩, step86334⟩, step86335⟩, True.intro⟩, step86336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41843 : Forces 13 101 9 [1,0,4,0,6,7,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19028 : Forces 13 101 8 [1,0,4,0,6,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41838⟩, True.intro⟩, step41839⟩, True.intro⟩, True.intro⟩, step41840⟩, step41841⟩, step41842⟩, step41843⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
