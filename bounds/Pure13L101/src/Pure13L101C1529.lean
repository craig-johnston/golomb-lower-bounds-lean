import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41844 : Forces 13 101 9 [1,0,4,0,6,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step147656 : Forces 13 101 11 [1,8,4,0,6,0,7,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step147657 : Forces 13 101 11 [1,8,4,10,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step225553 : Forces 13 101 12 [1,8,4,0,6,10,7,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step225554 : Forces 13 101 12 [1,8,4,11,6,10,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step225555 : Forces 13 101 12 [1,8,4,0,6,10,7,11,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x6532528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step424451 : Forces 13 101 15 [1,8,4,0,6,10,7,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424452 : Forces 13 101 15 [1,8,4,14,6,10,7,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step441458 : Forces 13 101 16 [1,8,4,0,6,10,7,14,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441459 : Forces 13 101 16 [1,8,4,15,6,10,7,14,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step441460 : Forces 13 101 16 [1,8,4,0,6,10,7,14,11,15,3,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step424453 : Forces 13 101 15 [1,8,4,0,6,10,7,14,11,0,3,2] [] Required := by
  refine splitGap ?_ step441458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424454 : Forces 13 101 15 [1,8,4,0,6,10,7,0,11,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387623 : Forces 13 101 14 [1,8,4,0,6,10,7,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step424451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424453⟩, True.intro⟩, step424454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318691 : Forces 13 101 13 [1,8,4,0,6,10,7,0,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387623
  decide +kernel

theorem step225556 : Forces 13 101 12 [1,8,4,0,6,10,7,0,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318691
  decide +kernel

theorem step225557 : Forces 13 101 12 [1,8,4,0,6,10,7,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step147658 : Forces 13 101 11 [1,8,4,0,6,10,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step225553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225555⟩, step225556⟩, step225557⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225558 : Forces 13 101 12 [1,8,4,0,6,0,7,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step225559 : Forces 13 101 12 [1,8,4,11,6,0,7,10,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225560 : Forces 13 101 12 [1,8,4,0,6,11,7,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step424455 : Forces 13 101 15 [1,8,4,0,6,0,7,10,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step441461 : Forces 13 101 16 [1,8,4,14,6,0,7,10,11,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step441462 : Forces 13 101 16 [1,8,4,14,6,15,7,10,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step441463 : Forces 13 101 16 [1,8,4,14,6,0,7,10,11,15,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step424456 : Forces 13 101 15 [1,8,4,14,6,0,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step441461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424457 : Forces 13 101 15 [1,8,4,0,6,14,7,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step424458 : Forces 13 101 15 [1,8,4,0,6,0,7,10,11,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387624 : Forces 13 101 14 [1,8,4,0,6,0,7,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step424455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424456⟩, True.intro⟩, step424457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318692 : Forces 13 101 13 [1,8,4,0,6,0,7,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387624
  decide +kernel

theorem step225561 : Forces 13 101 12 [1,8,4,0,6,0,7,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318692
  decide +kernel

theorem step225562 : Forces 13 101 12 [1,8,4,0,6,0,7,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step147659 : Forces 13 101 11 [1,8,4,0,6,0,7,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step225558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225559⟩, True.intro⟩, step225560⟩, True.intro⟩, True.intro⟩, step225561⟩, step225562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225563 : Forces 13 101 12 [1,8,4,0,6,0,7,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225564 : Forces 13 101 12 [1,8,4,11,6,0,7,0,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step424459 : Forces 13 101 15 [1,8,4,0,6,11,7,0,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424460 : Forces 13 101 15 [1,8,4,14,6,11,7,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step424461 : Forces 13 101 15 [1,8,4,0,6,11,7,14,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step424462 : Forces 13 101 15 [1,8,4,0,6,11,7,0,10,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step387625 : Forces 13 101 14 [1,8,4,0,6,11,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step424459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424461⟩, True.intro⟩, step424462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318693 : Forces 13 101 13 [1,8,4,0,6,11,7,0,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387625
  decide +kernel

theorem step225565 : Forces 13 101 12 [1,8,4,0,6,11,7,0,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318693
  decide +kernel

theorem step424463 : Forces 13 101 15 [1,8,4,0,6,0,7,11,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424464 : Forces 13 101 15 [1,8,4,14,6,0,7,11,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step424465 : Forces 13 101 15 [1,8,4,0,6,14,7,11,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step441464 : Forces 13 101 16 [1,8,4,0,6,0,7,11,10,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step441465 : Forces 13 101 16 [1,8,4,15,6,0,7,11,10,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step441466 : Forces 13 101 16 [1,8,4,0,6,15,7,11,10,14,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424466 : Forces 13 101 15 [1,8,4,0,6,0,7,11,10,14,3,2] [] Required := by
  refine splitGap ?_ step441464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441465⟩, True.intro⟩, step441466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387626 : Forces 13 101 14 [1,8,4,0,6,0,7,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step424463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424464⟩, True.intro⟩, step424465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318694 : Forces 13 101 13 [1,8,4,0,6,0,7,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387626
  decide +kernel

theorem step225566 : Forces 13 101 12 [1,8,4,0,6,0,7,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318694
  decide +kernel

theorem step225567 : Forces 13 101 12 [1,8,4,0,6,0,7,0,10,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step147660 : Forces 13 101 11 [1,8,4,0,6,0,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step225563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225564⟩, True.intro⟩, step225565⟩, True.intro⟩, step225566⟩, True.intro⟩, step225567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147661 : Forces 13 101 11 [1,8,4,0,6,0,7,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86337 : Forces 13 101 10 [1,8,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step147656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147657⟩, True.intro⟩, step147658⟩, True.intro⟩, step147659⟩, step147660⟩, step147661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41845 : Forces 13 101 9 [1,8,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86337
  decide +kernel

theorem step41846 : Forces 13 101 9 [1,0,4,8,6,0,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step86338 : Forces 13 101 10 [1,0,4,0,6,8,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step86339 : Forces 13 101 10 [1,9,4,0,6,8,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step86340 : Forces 13 101 10 [1,0,4,9,6,8,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step147662 : Forces 13 101 11 [1,0,4,0,6,8,7,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step147663 : Forces 13 101 11 [1,10,4,0,6,8,7,9,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147664 : Forces 13 101 11 [1,0,4,10,6,8,7,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step225568 : Forces 13 101 12 [1,0,4,0,6,8,7,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225569 : Forces 13 101 12 [1,11,4,0,6,8,7,9,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225570 : Forces 13 101 12 [1,0,4,11,6,8,7,9,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step225571 : Forces 13 101 12 [1,0,4,0,6,8,7,9,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step147665 : Forces 13 101 11 [1,0,4,0,6,8,7,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step225568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225569⟩, True.intro⟩, step225570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225571⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147666 : Forces 13 101 11 [1,0,4,0,6,8,7,9,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86341 : Forces 13 101 10 [1,0,4,0,6,8,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147663⟩, True.intro⟩, step147664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147665⟩, step147666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147667 : Forces 13 101 11 [1,0,4,0,6,8,7,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147668 : Forces 13 101 11 [1,10,4,0,6,8,7,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147669 : Forces 13 101 11 [1,0,4,10,6,8,7,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step225572 : Forces 13 101 12 [1,0,4,0,6,8,7,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225573 : Forces 13 101 12 [1,11,4,0,6,8,7,10,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225574 : Forces 13 101 12 [1,0,4,11,6,8,7,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225575 : Forces 13 101 12 [1,0,4,0,6,8,7,10,9,11,3,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step147670 : Forces 13 101 11 [1,0,4,0,6,8,7,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step225572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225573⟩, True.intro⟩, step225574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147671 : Forces 13 101 11 [1,0,4,0,6,8,7,0,9,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86342 : Forces 13 101 10 [1,0,4,0,6,8,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step147667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147668⟩, True.intro⟩, step147669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147670⟩, True.intro⟩, step147671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86343 : Forces 13 101 10 [1,0,4,0,6,8,7,0,0,9,3,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step41847 : Forces 13 101 9 [1,0,4,0,6,8,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86339⟩, True.intro⟩, step86340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86341⟩, step86342⟩, step86343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86344 : Forces 13 101 10 [1,0,4,0,6,0,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step225576 : Forces 13 101 12 [1,9,4,0,6,0,7,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step225577 : Forces 13 101 12 [1,9,4,11,6,0,7,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step318695 : Forces 13 101 13 [1,9,4,0,6,11,7,8,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step318696 : Forces 13 101 13 [1,9,4,12,6,11,7,8,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step448337 : Forces 13 101 17 [1,9,4,0,6,11,7,8,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448338 : Forces 13 101 17 [1,9,4,16,6,11,7,8,12,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step448339 : Forces 13 101 17 [1,9,4,0,6,11,7,8,12,16,3,2] [] Required := by
  refine priced 1 [(1,p 0x2108)] ?_
  decide +kernel

theorem step441467 : Forces 13 101 16 [1,9,4,0,6,11,7,8,12,0,3,2] [] Required := by
  refine splitGap ?_ step448337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424467 : Forces 13 101 15 [1,9,4,0,6,11,7,8,12,0,3,2] [] Required := by
  refine advance 6 8 ?_ step441467
  decide +kernel

theorem step387627 : Forces 13 101 14 [1,9,4,0,6,11,7,8,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424467
  decide +kernel

theorem step318697 : Forces 13 101 13 [1,9,4,0,6,11,7,8,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387627
  decide +kernel

theorem step318698 : Forces 13 101 13 [1,9,4,0,6,11,7,8,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225578 : Forces 13 101 12 [1,9,4,0,6,11,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step318695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318697⟩, step318698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318699 : Forces 13 101 13 [1,9,4,0,6,0,7,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318700 : Forces 13 101 13 [1,9,4,12,6,0,7,8,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step318701 : Forces 13 101 13 [1,9,4,0,6,12,7,8,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step318702 : Forces 13 101 13 [1,9,4,0,6,0,7,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step225579 : Forces 13 101 12 [1,9,4,0,6,0,7,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step318699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318700⟩, True.intro⟩, step318701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225580 : Forces 13 101 12 [1,9,4,0,6,0,7,8,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147672 : Forces 13 101 11 [1,9,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step225576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225577⟩, True.intro⟩, step225578⟩, True.intro⟩, True.intro⟩, step225579⟩, step225580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86345 : Forces 13 101 10 [1,9,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147672
  decide +kernel

theorem step86346 : Forces 13 101 10 [1,0,4,9,6,0,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step86347 : Forces 13 101 10 [1,0,4,0,6,9,7,8,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step147673 : Forces 13 101 11 [1,0,4,0,6,0,7,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step147674 : Forces 13 101 11 [1,10,4,0,6,0,7,8,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step147675 : Forces 13 101 11 [1,0,4,10,6,0,7,8,9,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0xc98a48c520528e4c8314398818c3162882),(312,p 0x64c5245a904c8314398818c3162882),(625,p 0x326292294822398a18c4162882)] ?_
  decide +kernel

theorem step147676 : Forces 13 101 11 [1,0,4,0,6,10,7,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step147677 : Forces 13 101 11 [1,0,4,0,6,0,7,8,9,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86348 : Forces 13 101 10 [1,0,4,0,6,0,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step147673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147674⟩, True.intro⟩, step147675⟩, True.intro⟩, step147676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147678 : Forces 13 101 11 [1,0,4,0,6,0,7,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step147679 : Forces 13 101 11 [1,10,4,0,6,0,7,8,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step147680 : Forces 13 101 11 [1,0,4,10,6,0,7,8,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step225581 : Forces 13 101 12 [1,0,4,0,6,10,7,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225582 : Forces 13 101 12 [1,11,4,0,6,10,7,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225583 : Forces 13 101 12 [1,0,4,11,6,10,7,8,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step225584 : Forces 13 101 12 [1,0,4,0,6,10,7,8,11,9,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step147681 : Forces 13 101 11 [1,0,4,0,6,10,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step225581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225582⟩, True.intro⟩, step225583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147682 : Forces 13 101 11 [1,0,4,0,6,0,7,8,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86349 : Forces 13 101 10 [1,0,4,0,6,0,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step147678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147679⟩, True.intro⟩, step147680⟩, True.intro⟩, step147681⟩, True.intro⟩, True.intro⟩, step147682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41848 : Forces 13 101 9 [1,0,4,0,6,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86345⟩, True.intro⟩, step86346⟩, True.intro⟩, step86347⟩, True.intro⟩, True.intro⟩, step86348⟩, step86349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86350 : Forces 13 101 10 [1,0,4,0,6,0,7,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step225585 : Forces 13 101 12 [1,9,4,0,6,0,7,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225586 : Forces 13 101 12 [1,9,4,11,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4c73143988),(715,p 0x1931492a4a0e4473143188)] ?_
  decide +kernel

theorem step318703 : Forces 13 101 13 [1,9,4,0,6,11,7,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318704 : Forces 13 101 13 [1,9,4,12,6,11,7,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step441468 : Forces 13 101 16 [1,9,4,0,6,11,7,12,8,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441469 : Forces 13 101 16 [1,9,4,15,6,11,7,12,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step441470 : Forces 13 101 16 [1,9,4,0,6,11,7,12,8,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step424468 : Forces 13 101 15 [1,9,4,0,6,11,7,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step441468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387628 : Forces 13 101 14 [1,9,4,0,6,11,7,12,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424468
  decide +kernel

theorem step318705 : Forces 13 101 13 [1,9,4,0,6,11,7,12,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387628
  decide +kernel

theorem step318706 : Forces 13 101 13 [1,9,4,0,6,11,7,0,8,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step225587 : Forces 13 101 12 [1,9,4,0,6,11,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step318703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318705⟩, True.intro⟩, step318706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318707 : Forces 13 101 13 [1,9,4,0,6,0,7,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318708 : Forces 13 101 13 [1,9,4,12,6,0,7,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step318709 : Forces 13 101 13 [1,9,4,0,6,12,7,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step318710 : Forces 13 101 13 [1,9,4,0,6,0,7,11,8,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x44731458a41842082102),(1,p 0x111cc5162906)] ?_
  decide +kernel

theorem step225588 : Forces 13 101 12 [1,9,4,0,6,0,7,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step318707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318708⟩, True.intro⟩, step318709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225589 : Forces 13 101 12 [1,9,4,0,6,0,7,0,8,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step147683 : Forces 13 101 11 [1,9,4,0,6,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step225585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225586⟩, True.intro⟩, step225587⟩, True.intro⟩, step225588⟩, True.intro⟩, step225589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86351 : Forces 13 101 10 [1,9,4,0,6,0,7,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step147683
  decide +kernel

theorem step86352 : Forces 13 101 10 [1,0,4,9,6,0,7,0,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e4c831439881cc3162882),(1,p 0x19314932520e447314398818c3162882),(3,p 0x193149264a0e447314318818c3162882)] ?_
  decide +kernel

theorem step147684 : Forces 13 101 11 [1,0,4,0,6,9,7,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147685 : Forces 13 101 11 [1,10,4,0,6,9,7,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step147686 : Forces 13 101 11 [1,0,4,10,6,9,7,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step225590 : Forces 13 101 12 [1,0,4,0,6,9,7,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225591 : Forces 13 101 12 [1,11,4,0,6,9,7,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step225592 : Forces 13 101 12 [1,0,4,11,6,9,7,10,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225593 : Forces 13 101 12 [1,0,4,0,6,9,7,10,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147687 : Forces 13 101 11 [1,0,4,0,6,9,7,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step225590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225591⟩, True.intro⟩, step225592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147688 : Forces 13 101 11 [1,0,4,0,6,9,7,0,8,10,3,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step86353 : Forces 13 101 10 [1,0,4,0,6,9,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step147684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147685⟩, True.intro⟩, step147686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147687⟩, True.intro⟩, step147688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147689 : Forces 13 101 11 [1,0,4,0,6,0,7,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step318711 : Forces 13 101 13 [1,10,4,0,6,0,7,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318712 : Forces 13 101 13 [1,10,4,12,6,0,7,9,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step387629 : Forces 13 101 14 [1,10,4,0,6,12,7,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step387630 : Forces 13 101 14 [1,10,4,13,6,12,7,9,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step387631 : Forces 13 101 14 [1,10,4,0,6,12,7,9,8,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step318713 : Forces 13 101 13 [1,10,4,0,6,12,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step387629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318714 : Forces 13 101 13 [1,10,4,0,6,0,7,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225594 : Forces 13 101 12 [1,10,4,0,6,0,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step318711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318712⟩, True.intro⟩, step318713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147690 : Forces 13 101 11 [1,10,4,0,6,0,7,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225594
  decide +kernel

theorem step147691 : Forces 13 101 11 [1,0,4,10,6,0,7,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step147692 : Forces 13 101 11 [1,0,4,0,6,10,7,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step147693 : Forces 13 101 11 [1,0,4,0,6,0,7,9,8,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86354 : Forces 13 101 10 [1,0,4,0,6,0,7,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step147689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147690⟩, True.intro⟩, step147691⟩, True.intro⟩, step147692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86355 : Forces 13 101 10 [1,0,4,0,6,0,7,0,8,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41849 : Forces 13 101 9 [1,0,4,0,6,0,7,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86351⟩, True.intro⟩, step86352⟩, True.intro⟩, step86353⟩, True.intro⟩, step86354⟩, True.intro⟩, step86355⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86356 : Forces 13 101 10 [1,0,4,0,6,0,7,0,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step86357 : Forces 13 101 10 [1,9,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step86358 : Forces 13 101 10 [1,0,4,9,6,0,7,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step86359 : Forces 13 101 10 [1,0,4,0,6,9,7,0,0,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x5d3210710830b14830e1882)] ?_
  decide +kernel

theorem step147694 : Forces 13 101 11 [1,0,4,0,6,0,7,9,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step147695 : Forces 13 101 11 [1,10,4,0,6,0,7,9,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step147696 : Forces 13 101 11 [1,0,4,10,6,0,7,9,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step147697 : Forces 13 101 11 [1,0,4,0,6,10,7,9,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step147698 : Forces 13 101 11 [1,0,4,0,6,0,7,9,10,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86360 : Forces 13 101 10 [1,0,4,0,6,0,7,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step147694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147695⟩, True.intro⟩, step147696⟩, True.intro⟩, step147697⟩, True.intro⟩, True.intro⟩, step147698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86361 : Forces 13 101 10 [1,0,4,0,6,0,7,0,9,8,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41850 : Forces 13 101 9 [1,0,4,0,6,0,7,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step86356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86357⟩, True.intro⟩, step86358⟩, True.intro⟩, step86359⟩, True.intro⟩, step86360⟩, step86361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19029 : Forces 13 101 8 [1,0,4,0,6,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41845⟩, True.intro⟩, step41846⟩, True.intro⟩, step41847⟩, True.intro⟩, step41848⟩, step41849⟩, step41850⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
