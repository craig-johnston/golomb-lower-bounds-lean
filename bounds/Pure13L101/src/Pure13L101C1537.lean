import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41944 : Forces 13 101 9 [1,0,4,0,0,0,6,0,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step148100 : Forces 13 101 11 [1,8,4,0,0,0,6,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step148101 : Forces 13 101 11 [1,8,4,10,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step225887 : Forces 13 101 12 [1,8,4,0,10,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225888 : Forces 13 101 12 [1,8,4,11,10,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step424597 : Forces 13 101 15 [1,8,4,0,10,11,6,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424598 : Forces 13 101 15 [1,8,4,14,10,11,6,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step424599 : Forces 13 101 15 [1,8,4,0,10,11,6,14,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424600 : Forces 13 101 15 [1,8,4,0,10,11,6,0,7,14,3,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step387723 : Forces 13 101 14 [1,8,4,0,10,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step424597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424599⟩, True.intro⟩, step424600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318865 : Forces 13 101 13 [1,8,4,0,10,11,6,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387723
  decide +kernel

theorem step225889 : Forces 13 101 12 [1,8,4,0,10,11,6,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318865
  decide +kernel

theorem step424601 : Forces 13 101 15 [1,8,4,0,10,0,6,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step424602 : Forces 13 101 15 [1,8,4,14,10,0,6,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step424603 : Forces 13 101 15 [1,8,4,0,10,14,6,11,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step424604 : Forces 13 101 15 [1,8,4,0,10,0,6,11,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387724 : Forces 13 101 14 [1,8,4,0,10,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step424601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424602⟩, True.intro⟩, step424603⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318866 : Forces 13 101 13 [1,8,4,0,10,0,6,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387724
  decide +kernel

theorem step225890 : Forces 13 101 12 [1,8,4,0,10,0,6,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318866
  decide +kernel

theorem step225891 : Forces 13 101 12 [1,8,4,0,10,0,6,0,7,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x990838f1cc5162906),(1,p 0x1084063182108),(1,p 0x4210)] ?_
  decide +kernel

theorem step148102 : Forces 13 101 11 [1,8,4,0,10,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225888⟩, True.intro⟩, step225889⟩, True.intro⟩, step225890⟩, True.intro⟩, step225891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225892 : Forces 13 101 12 [1,8,4,0,0,10,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step225893 : Forces 13 101 12 [1,8,4,11,0,10,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e3452902946),(3333,p 0x8420294a)] ?_
  decide +kernel

theorem step424605 : Forces 13 101 15 [1,8,4,0,11,10,6,0,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424606 : Forces 13 101 15 [1,8,4,14,11,10,6,0,7,0,3,2] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step424607 : Forces 13 101 15 [1,8,4,0,11,10,6,14,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step424608 : Forces 13 101 15 [1,8,4,0,11,10,6,0,7,14,3,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step387725 : Forces 13 101 14 [1,8,4,0,11,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step424605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424607⟩, True.intro⟩, step424608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318867 : Forces 13 101 13 [1,8,4,0,11,10,6,0,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387725
  decide +kernel

theorem step225894 : Forces 13 101 12 [1,8,4,0,11,10,6,0,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318867
  decide +kernel

theorem step424609 : Forces 13 101 15 [1,8,4,0,0,10,6,11,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step424610 : Forces 13 101 15 [1,8,4,14,0,10,6,11,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step424611 : Forces 13 101 15 [1,8,4,0,14,10,6,11,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step424612 : Forces 13 101 15 [1,8,4,0,0,10,6,11,7,14,3,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step387726 : Forces 13 101 14 [1,8,4,0,0,10,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step424609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424610⟩, step424611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318868 : Forces 13 101 13 [1,8,4,0,0,10,6,11,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387726
  decide +kernel

theorem step225895 : Forces 13 101 12 [1,8,4,0,0,10,6,11,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318868
  decide +kernel

theorem step225896 : Forces 13 101 12 [1,8,4,0,0,10,6,0,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148103 : Forces 13 101 11 [1,8,4,0,0,10,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225893⟩, step225894⟩, True.intro⟩, True.intro⟩, step225895⟩, True.intro⟩, step225896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225897 : Forces 13 101 12 [1,8,4,0,0,0,6,10,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step225898 : Forces 13 101 12 [1,8,4,11,0,0,6,10,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step424613 : Forces 13 101 15 [1,8,4,0,11,0,6,10,7,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step441550 : Forces 13 101 16 [1,8,4,14,11,0,6,10,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step441551 : Forces 13 101 16 [1,8,4,14,11,15,6,10,7,0,3,2] [] Required := by
  refine collision 0 5 5 9 38 ?_
  decide +kernel

theorem step441552 : Forces 13 101 16 [1,8,4,14,11,0,6,10,7,15,3,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step424614 : Forces 13 101 15 [1,8,4,14,11,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step441550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441553 : Forces 13 101 16 [1,8,4,0,11,14,6,10,7,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441554 : Forces 13 101 16 [1,8,4,15,11,14,6,10,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step441555 : Forces 13 101 16 [1,8,4,0,11,14,6,10,7,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step424615 : Forces 13 101 15 [1,8,4,0,11,14,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step441553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424616 : Forces 13 101 15 [1,8,4,0,11,0,6,10,7,14,3,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step387727 : Forces 13 101 14 [1,8,4,0,11,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step424613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424614⟩, True.intro⟩, step424615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318869 : Forces 13 101 13 [1,8,4,0,11,0,6,10,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387727
  decide +kernel

theorem step225899 : Forces 13 101 12 [1,8,4,0,11,0,6,10,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318869
  decide +kernel

theorem step225900 : Forces 13 101 12 [1,8,4,0,0,11,6,10,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step225901 : Forces 13 101 12 [1,8,4,0,0,0,6,10,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148104 : Forces 13 101 11 [1,8,4,0,0,0,6,10,7,0,3,2] [] Required := by
  refine splitGap ?_ step225897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225898⟩, step225899⟩, step225900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148105 : Forces 13 101 11 [1,8,4,0,0,0,6,0,7,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86657 : Forces 13 101 10 [1,8,4,0,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step148100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148101⟩, step148102⟩, step148103⟩, True.intro⟩, step148104⟩, True.intro⟩, step148105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41945 : Forces 13 101 9 [1,8,4,0,0,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86657
  decide +kernel

theorem step86658 : Forces 13 101 10 [1,0,4,8,0,0,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step86659 : Forces 13 101 10 [1,9,4,8,0,0,6,0,7,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step86660 : Forces 13 101 10 [1,0,4,8,9,0,6,0,7,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e4c831439881cc3162882),(1,p 0x19314932520e447314398818c3162882),(3,p 0x193149264a0e447314318818c3162882)] ?_
  decide +kernel

theorem step86661 : Forces 13 101 10 [1,0,4,8,0,9,6,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step148106 : Forces 13 101 11 [1,0,4,8,0,0,6,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148107 : Forces 13 101 11 [1,10,4,8,0,0,6,9,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step148108 : Forces 13 101 11 [1,0,4,8,10,0,6,9,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step148109 : Forces 13 101 11 [1,0,4,8,0,10,6,9,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148110 : Forces 13 101 11 [1,0,4,8,0,0,6,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86662 : Forces 13 101 10 [1,0,4,8,0,0,6,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step148106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148107⟩, True.intro⟩, True.intro⟩, step148108⟩, step148109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86663 : Forces 13 101 10 [1,0,4,8,0,0,6,0,7,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41946 : Forces 13 101 9 [1,0,4,8,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86659⟩, True.intro⟩, True.intro⟩, step86660⟩, step86661⟩, True.intro⟩, step86662⟩, True.intro⟩, step86663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86664 : Forces 13 101 10 [1,0,4,0,8,0,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step225902 : Forces 13 101 12 [1,9,4,0,8,0,6,0,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step225903 : Forces 13 101 12 [1,9,4,11,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x193149264a0e4473143188),(556,p 0xc98a49325071e398a),(1111,p 0x9420318c)] ?_
  decide +kernel

theorem step318870 : Forces 13 101 13 [1,9,4,0,8,11,6,0,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step318871 : Forces 13 101 13 [1,9,4,12,8,11,6,0,7,0,3,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step318872 : Forces 13 101 13 [1,9,4,0,8,11,6,12,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step318873 : Forces 13 101 13 [1,9,4,0,8,11,6,0,7,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225904 : Forces 13 101 12 [1,9,4,0,8,11,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step318870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318872⟩, True.intro⟩, step318873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318874 : Forces 13 101 13 [1,9,4,0,8,0,6,11,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step318875 : Forces 13 101 13 [1,9,4,12,8,0,6,11,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step318876 : Forces 13 101 13 [1,9,4,0,8,12,6,11,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step318877 : Forces 13 101 13 [1,9,4,0,8,0,6,11,7,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225905 : Forces 13 101 12 [1,9,4,0,8,0,6,11,7,0,3,2] [] Required := by
  refine splitGap ?_ step318874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318875⟩, True.intro⟩, step318876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225906 : Forces 13 101 12 [1,9,4,0,8,0,6,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148111 : Forces 13 101 11 [1,9,4,0,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step225902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225903⟩, True.intro⟩, step225904⟩, True.intro⟩, step225905⟩, True.intro⟩, step225906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86665 : Forces 13 101 10 [1,9,4,0,8,0,6,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148111
  decide +kernel

theorem step86666 : Forces 13 101 10 [1,0,4,9,8,0,6,0,7,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step148112 : Forces 13 101 11 [1,0,4,0,8,9,6,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148113 : Forces 13 101 11 [1,10,4,0,8,9,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step148114 : Forces 13 101 11 [1,0,4,10,8,9,6,0,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step148115 : Forces 13 101 11 [1,0,4,0,8,9,6,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148116 : Forces 13 101 11 [1,0,4,0,8,9,6,0,7,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86667 : Forces 13 101 10 [1,0,4,0,8,9,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step148112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148113⟩, True.intro⟩, step148114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148115⟩, True.intro⟩, step148116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148117 : Forces 13 101 11 [1,0,4,0,8,0,6,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148118 : Forces 13 101 11 [1,10,4,0,8,0,6,9,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148119 : Forces 13 101 11 [1,0,4,10,8,0,6,9,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step148120 : Forces 13 101 11 [1,0,4,0,8,10,6,9,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148121 : Forces 13 101 11 [1,0,4,0,8,0,6,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86668 : Forces 13 101 10 [1,0,4,0,8,0,6,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step148117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148118⟩, True.intro⟩, step148119⟩, True.intro⟩, step148120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86669 : Forces 13 101 10 [1,0,4,0,8,0,6,0,7,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41947 : Forces 13 101 9 [1,0,4,0,8,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86665⟩, True.intro⟩, step86666⟩, True.intro⟩, step86667⟩, True.intro⟩, step86668⟩, True.intro⟩, step86669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86670 : Forces 13 101 10 [1,0,4,0,0,8,6,0,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step86671 : Forces 13 101 10 [1,9,4,0,0,8,6,0,7,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step86672 : Forces 13 101 10 [1,0,4,9,0,8,6,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step148122 : Forces 13 101 11 [1,0,4,0,9,8,6,0,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step148123 : Forces 13 101 11 [1,10,4,0,9,8,6,0,7,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step148124 : Forces 13 101 11 [1,0,4,10,9,8,6,0,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step148125 : Forces 13 101 11 [1,0,4,0,9,8,6,10,7,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148126 : Forces 13 101 11 [1,0,4,0,9,8,6,0,7,10,3,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step86673 : Forces 13 101 10 [1,0,4,0,9,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step148122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148123⟩, True.intro⟩, step148124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148125⟩, True.intro⟩, step148126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148127 : Forces 13 101 11 [1,0,4,0,0,8,6,9,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148128 : Forces 13 101 11 [1,10,4,0,0,8,6,9,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148129 : Forces 13 101 11 [1,0,4,10,0,8,6,9,7,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step225907 : Forces 13 101 12 [1,0,4,0,10,8,6,9,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225908 : Forces 13 101 12 [1,11,4,0,10,8,6,9,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step225909 : Forces 13 101 12 [1,0,4,11,10,8,6,9,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step225910 : Forces 13 101 12 [1,0,4,0,10,8,6,9,7,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148130 : Forces 13 101 11 [1,0,4,0,10,8,6,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step225907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225908⟩, True.intro⟩, step225909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148131 : Forces 13 101 11 [1,0,4,0,0,8,6,9,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86674 : Forces 13 101 10 [1,0,4,0,0,8,6,9,7,0,3,2] [] Required := by
  refine splitGap ?_ step148127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148128⟩, True.intro⟩, step148129⟩, step148130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86675 : Forces 13 101 10 [1,0,4,0,0,8,6,0,7,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41948 : Forces 13 101 9 [1,0,4,0,0,8,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step86670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86671⟩, True.intro⟩, step86672⟩, step86673⟩, True.intro⟩, True.intro⟩, step86674⟩, True.intro⟩, step86675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86676 : Forces 13 101 10 [1,0,4,0,0,0,6,8,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step86677 : Forces 13 101 10 [1,9,4,0,0,0,6,8,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step148132 : Forces 13 101 11 [1,0,4,9,0,0,6,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148133 : Forces 13 101 11 [1,10,4,9,0,0,6,8,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148134 : Forces 13 101 11 [1,0,4,9,10,0,6,8,7,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step225911 : Forces 13 101 12 [1,0,4,9,0,10,6,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step225912 : Forces 13 101 12 [1,11,4,9,0,10,6,8,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step225913 : Forces 13 101 12 [1,0,4,9,11,10,6,8,7,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step225914 : Forces 13 101 12 [1,0,4,9,0,10,6,8,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148135 : Forces 13 101 11 [1,0,4,9,0,10,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step225911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225912⟩, True.intro⟩, True.intro⟩, step225913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148136 : Forces 13 101 11 [1,0,4,9,0,0,6,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86678 : Forces 13 101 10 [1,0,4,9,0,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step148132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148133⟩, True.intro⟩, True.intro⟩, step148134⟩, step148135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148137 : Forces 13 101 11 [1,0,4,0,9,0,6,8,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148138 : Forces 13 101 11 [1,10,4,0,9,0,6,8,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148139 : Forces 13 101 11 [1,0,4,10,9,0,6,8,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step225915 : Forces 13 101 12 [1,0,4,0,9,10,6,8,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225916 : Forces 13 101 12 [1,11,4,0,9,10,6,8,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step225917 : Forces 13 101 12 [1,0,4,11,9,10,6,8,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step225918 : Forces 13 101 12 [1,0,4,0,9,10,6,8,7,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148140 : Forces 13 101 11 [1,0,4,0,9,10,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step225915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225916⟩, True.intro⟩, step225917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148141 : Forces 13 101 11 [1,0,4,0,9,0,6,8,7,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86679 : Forces 13 101 10 [1,0,4,0,9,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step148137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148138⟩, True.intro⟩, step148139⟩, True.intro⟩, step148140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86680 : Forces 13 101 10 [1,0,4,0,0,9,6,8,7,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step86681 : Forces 13 101 10 [1,0,4,0,0,0,6,8,7,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41949 : Forces 13 101 9 [1,0,4,0,0,0,6,8,7,0,3,2] [] Required := by
  refine splitGap ?_ step86676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86677⟩, True.intro⟩, step86678⟩, step86679⟩, step86680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41950 : Forces 13 101 9 [1,0,4,0,0,0,6,0,7,8,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19047 : Forces 13 101 8 [1,0,4,0,0,0,6,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step41944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41945⟩, True.intro⟩, step41946⟩, step41947⟩, step41948⟩, True.intro⟩, step41949⟩, True.intro⟩, step41950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41951 : Forces 13 101 9 [1,0,4,0,0,0,6,0,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f1483162882),(1,p 0x3299283913cd1083122082),(1,p 0x9a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step41952 : Forces 13 101 9 [1,8,4,0,0,0,6,0,0,7,3,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step41953 : Forces 13 101 9 [1,0,4,8,0,0,6,0,0,7,3,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step86682 : Forces 13 101 10 [1,0,4,0,8,0,6,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step86683 : Forces 13 101 10 [1,9,4,0,8,0,6,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86684 : Forces 13 101 10 [1,0,4,9,8,0,6,0,0,7,3,2] [] Required := by
  refine priced 10002 [(357,p 0xcb2620e54831439881cc3162882),(179,p 0xcb2620e44831439881cc3162882),(1071,p 0x2a890838f18c50e1882),(357,p 0xaa2420e1cc60e1882)] ?_
  decide +kernel

theorem step86685 : Forces 13 101 10 [1,0,4,0,8,9,6,0,0,7,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step225919 : Forces 13 101 12 [1,0,4,0,8,0,6,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step225920 : Forces 13 101 12 [1,11,4,0,8,0,6,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225921 : Forces 13 101 12 [1,0,4,11,8,0,6,9,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step387728 : Forces 13 101 14 [1,0,4,0,8,11,6,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387729 : Forces 13 101 14 [1,13,4,0,8,11,6,9,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step387730 : Forces 13 101 14 [1,0,4,13,8,11,6,9,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387731 : Forces 13 101 14 [1,0,4,0,8,11,6,9,13,7,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step318878 : Forces 13 101 13 [1,0,4,0,8,11,6,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step387728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387729⟩, True.intro⟩, step387730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225922 : Forces 13 101 12 [1,0,4,0,8,11,6,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318878
  decide +kernel

theorem step225923 : Forces 13 101 12 [1,0,4,0,8,0,6,9,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step148142 : Forces 13 101 11 [1,0,4,0,8,0,6,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step225919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225920⟩, True.intro⟩, step225921⟩, True.intro⟩, step225922⟩, True.intro⟩, True.intro⟩, step225923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86686 : Forces 13 101 10 [1,0,4,0,8,0,6,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148142
  decide +kernel

theorem step86687 : Forces 13 101 10 [1,0,4,0,8,0,6,0,9,7,3,2] [] Required := by
  refine priced 10002 [(417,p 0x64c41c990628f1883162882),(416,p 0x4c841c88e628b14830e1882),(1250,p 0x44841c78c628b10830e1882),(417,p 0x4210)] ?_
  decide +kernel

theorem step41954 : Forces 13 101 9 [1,0,4,0,8,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step86682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86683⟩, True.intro⟩, step86684⟩, True.intro⟩, step86685⟩, True.intro⟩, step86686⟩, step86687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86688 : Forces 13 101 10 [1,0,4,0,0,8,6,0,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f1483162882),(1,p 0x194c941c420c3cd1083122082),(1,p 0x26990838d14840e1882)] ?_
  decide +kernel

theorem step86689 : Forces 13 101 10 [1,9,4,0,0,8,6,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step225924 : Forces 13 101 12 [1,0,4,9,0,8,6,0,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250622394814a3162882),(1,p 0x653250710830f18a4122082),(1,p 0x26990838d14a40e1882)] ?_
  decide +kernel

theorem step225925 : Forces 13 101 12 [1,11,4,9,0,8,6,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225926 : Forces 13 101 12 [1,0,4,9,11,8,6,0,0,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c2105162882),(1,p 0xca64a0e2106122082),(1,p 0x4d321070e1882)] ?_
  decide +kernel

theorem step225927 : Forces 13 101 12 [1,0,4,9,0,8,6,11,0,7,3,2] [] Required := by
  refine priced 10005 [(556,p 0x64c4a0624e25262241481ca3162882),(2777,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step225928 : Forces 13 101 12 [1,0,4,9,0,8,6,0,11,7,3,2] [] Required := by
  refine priced 4 [(1,p 0x990838d14a40e1882),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step148143 : Forces 13 101 11 [1,0,4,9,0,8,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step225924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225925⟩, True.intro⟩, True.intro⟩, step225926⟩, True.intro⟩, True.intro⟩, step225927⟩, step225928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86690 : Forces 13 101 10 [1,0,4,9,0,8,6,0,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148143
  decide +kernel

theorem step86691 : Forces 13 101 10 [1,0,4,0,9,8,6,0,0,7,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step225929 : Forces 13 101 12 [1,0,4,0,0,8,6,9,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step225930 : Forces 13 101 12 [1,11,4,0,0,8,6,9,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225931 : Forces 13 101 12 [1,0,4,11,0,8,6,9,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step387732 : Forces 13 101 14 [1,0,4,0,11,8,6,9,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387733 : Forces 13 101 14 [1,13,4,0,11,8,6,9,0,7,3,2] [] Required := by
  refine collision 0 2 5 7 14 ?_
  decide +kernel

theorem step448382 : Forces 13 101 17 [1,0,4,13,11,8,6,9,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step448383 : Forces 13 101 17 [1,16,4,13,11,8,6,9,0,7,3,2] [] Required := by
  refine collision 0 4 4 8 34 ?_
  decide +kernel

theorem step448384 : Forces 13 101 17 [1,0,4,13,11,8,6,9,16,7,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441556 : Forces 13 101 16 [1,0,4,13,11,8,6,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step448382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step448383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424617 : Forces 13 101 15 [1,0,4,13,11,8,6,9,0,7,3,2] [] Required := by
  refine advance 6 8 ?_ step441556
  decide +kernel

theorem step387734 : Forces 13 101 14 [1,0,4,13,11,8,6,9,0,7,3,2] [] Required := by
  refine advance 5 7 ?_ step424617
  decide +kernel

theorem step387735 : Forces 13 101 14 [1,0,4,0,11,8,6,9,13,7,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step318879 : Forces 13 101 13 [1,0,4,0,11,8,6,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step387732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387733⟩, True.intro⟩, step387734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225932 : Forces 13 101 12 [1,0,4,0,11,8,6,9,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318879
  decide +kernel

theorem step225933 : Forces 13 101 12 [1,0,4,0,0,8,6,9,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step148144 : Forces 13 101 11 [1,0,4,0,0,8,6,9,0,7,3,2] [] Required := by
  refine splitGap ?_ step225929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225930⟩, True.intro⟩, step225931⟩, step225932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86692 : Forces 13 101 10 [1,0,4,0,0,8,6,9,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148144
  decide +kernel

theorem step86693 : Forces 13 101 10 [1,0,4,0,0,8,6,0,9,7,3,2] [] Required := by
  refine priced 9998 [(312,p 0x64c41c520c44f1c83162882),(1251,p 0x44841c420c3cb10830e1882),(312,p 0x22420e34910830e1882),(625,p 0x22420e2c910830a1082)] ?_
  decide +kernel

theorem step41955 : Forces 13 101 9 [1,0,4,0,0,8,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step86688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86689⟩, True.intro⟩, step86690⟩, step86691⟩, True.intro⟩, True.intro⟩, step86692⟩, step86693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86694 : Forces 13 101 10 [1,0,4,0,0,0,6,8,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step86695 : Forces 13 101 10 [1,9,4,0,0,0,6,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86696 : Forces 13 101 10 [1,0,4,9,0,0,6,8,0,7,3,2] [] Required := by
  refine priced 10000 [(714,p 0xc98940c49c9a239481ca3162882),(715,p 0x12948f14a50e1882),(714,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step225934 : Forces 13 101 12 [1,0,4,0,9,0,6,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step225935 : Forces 13 101 12 [1,11,4,0,9,0,6,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225936 : Forces 13 101 12 [1,0,4,11,9,0,6,8,0,7,3,2] [] Required := by
  refine priced 10002 [(682,p 0x64c4a0624e4c831439881cc3162882),(227,p 0x12948f18c50e1882),(909,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step387736 : Forces 13 101 14 [1,0,4,0,9,11,6,8,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387737 : Forces 13 101 14 [1,13,4,0,9,11,6,8,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step387738 : Forces 13 101 14 [1,0,4,13,9,11,6,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387739 : Forces 13 101 14 [1,0,4,0,9,11,6,8,13,7,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step318880 : Forces 13 101 13 [1,0,4,0,9,11,6,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step387736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387737⟩, True.intro⟩, step387738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225937 : Forces 13 101 12 [1,0,4,0,9,11,6,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318880
  decide +kernel

theorem step225938 : Forces 13 101 12 [1,0,4,0,9,0,6,8,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step148145 : Forces 13 101 11 [1,0,4,0,9,0,6,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step225934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225935⟩, True.intro⟩, step225936⟩, True.intro⟩, step225937⟩, True.intro⟩, True.intro⟩, step225938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86697 : Forces 13 101 10 [1,0,4,0,9,0,6,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148145
  decide +kernel

theorem step225939 : Forces 13 101 12 [1,0,4,0,0,9,6,8,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step225940 : Forces 13 101 12 [1,11,4,0,0,9,6,8,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step225941 : Forces 13 101 12 [1,0,4,11,0,9,6,8,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step387740 : Forces 13 101 14 [1,0,4,0,11,9,6,8,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387741 : Forces 13 101 14 [1,13,4,0,11,9,6,8,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step387742 : Forces 13 101 14 [1,0,4,13,11,9,6,8,0,7,3,2] [] Required := by
  refine priced 5001 [(341,p 0x64c4a0624e2526162882),(568,p 0x25290e1882)] ?_
  decide +kernel

theorem step387743 : Forces 13 101 14 [1,0,4,0,11,9,6,8,13,7,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step318881 : Forces 13 101 13 [1,0,4,0,11,9,6,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step387740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387741⟩, True.intro⟩, step387742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225942 : Forces 13 101 12 [1,0,4,0,11,9,6,8,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318881
  decide +kernel

theorem step225943 : Forces 13 101 12 [1,0,4,0,0,9,6,8,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step148146 : Forces 13 101 11 [1,0,4,0,0,9,6,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step225939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225940⟩, True.intro⟩, step225941⟩, step225942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86698 : Forces 13 101 10 [1,0,4,0,0,9,6,8,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148146
  decide +kernel

theorem step86699 : Forces 13 101 10 [1,0,4,0,0,0,6,8,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step41956 : Forces 13 101 9 [1,0,4,0,0,0,6,8,0,7,3,2] [] Required := by
  refine splitGap ?_ step86694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86695⟩, True.intro⟩, step86696⟩, step86697⟩, step86698⟩, True.intro⟩, True.intro⟩, step86699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41957 : Forces 13 101 9 [1,0,4,0,0,0,6,0,8,7,3,2] [] Required := by
  refine priced 10 [(1,p 0x99283913cb1483122082),(1,p 0x99283913cb14830e1882)] ?_
  decide +kernel

theorem step19048 : Forces 13 101 8 [1,0,4,0,0,0,6,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step41951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41952⟩, True.intro⟩, step41953⟩, step41954⟩, step41955⟩, True.intro⟩, step41956⟩, step41957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19049 : Forces 13 101 8 [1,0,4,0,0,0,0,6,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step86700 : Forces 13 101 10 [1,7,4,0,0,0,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step86701 : Forces 13 101 10 [1,7,4,9,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step148147 : Forces 13 101 11 [1,7,4,0,9,0,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step148148 : Forces 13 101 11 [1,7,4,10,9,0,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step387744 : Forces 13 101 14 [1,7,4,0,9,10,0,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step387745 : Forces 13 101 14 [1,7,4,13,9,10,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step387746 : Forces 13 101 14 [1,7,4,0,9,10,13,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step387747 : Forces 13 101 14 [1,7,4,0,9,10,0,6,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step387748 : Forces 13 101 14 [1,7,4,0,9,10,0,6,0,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x4a521ce7122106),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step318882 : Forces 13 101 13 [1,7,4,0,9,10,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step387744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387745⟩, True.intro⟩, True.intro⟩, step387746⟩, True.intro⟩, step387747⟩, step387748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225944 : Forces 13 101 12 [1,7,4,0,9,10,0,6,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318882
  decide +kernel

theorem step148149 : Forces 13 101 11 [1,7,4,0,9,10,0,6,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225944
  decide +kernel

theorem step148150 : Forces 13 101 11 [1,7,4,0,9,0,10,6,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step148151 : Forces 13 101 11 [1,7,4,0,9,0,0,6,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step148152 : Forces 13 101 11 [1,7,4,0,9,0,0,6,0,10,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940f18c6122106),(3334,p 0x4a523c63182108),(3333,p 0x318c)] ?_
  decide +kernel

theorem step86702 : Forces 13 101 10 [1,7,4,0,9,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148148⟩, True.intro⟩, step148149⟩, step148150⟩, True.intro⟩, step148151⟩, step148152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148153 : Forces 13 101 11 [1,7,4,0,0,9,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step148154 : Forces 13 101 11 [1,7,4,10,0,9,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step387749 : Forces 13 101 14 [1,7,4,0,10,9,0,6,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step387750 : Forces 13 101 14 [1,7,4,13,10,9,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step387751 : Forces 13 101 14 [1,7,4,0,10,9,13,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step387752 : Forces 13 101 14 [1,7,4,0,10,9,0,6,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step387753 : Forces 13 101 14 [1,7,4,0,10,9,0,6,0,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x4a521ce7122106),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step318883 : Forces 13 101 13 [1,7,4,0,10,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step387749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387750⟩, True.intro⟩, True.intro⟩, step387751⟩, True.intro⟩, step387752⟩, step387753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225945 : Forces 13 101 12 [1,7,4,0,10,9,0,6,0,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318883
  decide +kernel

theorem step148155 : Forces 13 101 11 [1,7,4,0,10,9,0,6,0,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225945
  decide +kernel

theorem step148156 : Forces 13 101 11 [1,7,4,0,0,9,10,6,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a45922106),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step148157 : Forces 13 101 11 [1,7,4,0,0,9,0,6,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step148158 : Forces 13 101 11 [1,7,4,0,0,9,0,6,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a504473986922106),(1,p 0x12948739c6922106)] ?_
  decide +kernel

theorem step86703 : Forces 13 101 10 [1,7,4,0,0,9,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148154⟩, step148155⟩, True.intro⟩, step148156⟩, True.intro⟩, step148157⟩, step148158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86704 : Forces 13 101 10 [1,7,4,0,0,0,9,6,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step86705 : Forces 13 101 10 [1,7,4,0,0,0,0,6,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step86706 : Forces 13 101 10 [1,7,4,0,0,0,0,6,0,9,3,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step41958 : Forces 13 101 9 [1,7,4,0,0,0,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86701⟩, step86702⟩, step86703⟩, step86704⟩, True.intro⟩, step86705⟩, step86706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19050 : Forces 13 101 8 [1,7,4,0,0,0,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41958
  decide +kernel

end Pure13L101
