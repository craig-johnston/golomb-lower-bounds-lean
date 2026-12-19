import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step86424 : Forces 13 101 10 [1,7,4,0,0,6,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step86425 : Forces 13 101 10 [1,7,4,9,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step86426 : Forces 13 101 10 [1,7,4,0,9,6,0,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x55344739c2108)] ?_
  decide +kernel

theorem step86427 : Forces 13 101 10 [1,7,4,0,0,6,9,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5532108162108)] ?_
  decide +kernel

theorem step147779 : Forces 13 101 11 [1,7,4,0,0,6,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step147780 : Forces 13 101 11 [1,7,4,10,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step147781 : Forces 13 101 11 [1,7,4,0,10,6,0,9,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step147782 : Forces 13 101 11 [1,7,4,0,0,6,10,9,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a45922106),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step387655 : Forces 13 101 14 [1,7,4,0,0,6,0,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step424508 : Forces 13 101 15 [1,7,4,13,0,6,0,9,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step441495 : Forces 13 101 16 [1,7,4,13,14,6,0,9,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step441496 : Forces 13 101 16 [1,7,4,13,14,6,15,9,10,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step441497 : Forces 13 101 16 [1,7,4,13,14,6,0,9,10,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424509 : Forces 13 101 15 [1,7,4,13,14,6,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step441495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441496⟩, True.intro⟩, True.intro⟩, step441497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441498 : Forces 13 101 16 [1,7,4,13,0,6,14,9,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step441499 : Forces 13 101 16 [1,7,4,13,15,6,14,9,10,0,3,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step441500 : Forces 13 101 16 [1,7,4,13,0,6,14,9,10,15,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step424510 : Forces 13 101 15 [1,7,4,13,0,6,14,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step441498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424511 : Forces 13 101 15 [1,7,4,13,0,6,0,9,10,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step387656 : Forces 13 101 14 [1,7,4,13,0,6,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step424508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424509⟩, True.intro⟩, step424510⟩, True.intro⟩, True.intro⟩, step424511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387657 : Forces 13 101 14 [1,7,4,0,13,6,0,9,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step387658 : Forces 13 101 14 [1,7,4,0,0,6,13,9,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step387659 : Forces 13 101 14 [1,7,4,0,0,6,0,9,10,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step318766 : Forces 13 101 13 [1,7,4,0,0,6,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step387655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387656⟩, step387657⟩, True.intro⟩, step387658⟩, True.intro⟩, True.intro⟩, step387659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225687 : Forces 13 101 12 [1,7,4,0,0,6,0,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318766
  decide +kernel

theorem step147783 : Forces 13 101 11 [1,7,4,0,0,6,0,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225687
  decide +kernel

theorem step147784 : Forces 13 101 11 [1,7,4,0,0,6,0,9,0,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x2a4a504473986922106),(1,p 0x12948739c6922106)] ?_
  decide +kernel

theorem step86428 : Forces 13 101 10 [1,7,4,0,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147780⟩, step147781⟩, True.intro⟩, step147782⟩, True.intro⟩, step147783⟩, step147784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147785 : Forces 13 101 11 [1,7,4,0,0,6,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step147786 : Forces 13 101 11 [1,7,4,10,0,6,0,0,9,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step147787 : Forces 13 101 11 [1,7,4,0,10,6,0,0,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step147788 : Forces 13 101 11 [1,7,4,0,0,6,10,0,9,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step387660 : Forces 13 101 14 [1,7,4,0,0,6,0,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step424512 : Forces 13 101 15 [1,7,4,13,0,6,0,10,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step441501 : Forces 13 101 16 [1,7,4,13,14,6,0,10,9,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step441502 : Forces 13 101 16 [1,7,4,13,14,6,15,10,9,0,3,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step441503 : Forces 13 101 16 [1,7,4,13,14,6,0,10,9,15,3,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step424513 : Forces 13 101 15 [1,7,4,13,14,6,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step441501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441502⟩, True.intro⟩, True.intro⟩, step441503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424514 : Forces 13 101 15 [1,7,4,13,0,6,14,10,9,0,3,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step424515 : Forces 13 101 15 [1,7,4,13,0,6,0,10,9,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step387661 : Forces 13 101 14 [1,7,4,13,0,6,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step424512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424513⟩, True.intro⟩, step424514⟩, True.intro⟩, True.intro⟩, step424515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387662 : Forces 13 101 14 [1,7,4,0,13,6,0,10,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step387663 : Forces 13 101 14 [1,7,4,0,0,6,13,10,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step387664 : Forces 13 101 14 [1,7,4,0,0,6,0,10,9,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x3c73986922106)] ?_
  decide +kernel

theorem step318767 : Forces 13 101 13 [1,7,4,0,0,6,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step387660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387661⟩, step387662⟩, True.intro⟩, step387663⟩, True.intro⟩, True.intro⟩, step387664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225688 : Forces 13 101 12 [1,7,4,0,0,6,0,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318767
  decide +kernel

theorem step147789 : Forces 13 101 11 [1,7,4,0,0,6,0,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step225688
  decide +kernel

theorem step147790 : Forces 13 101 11 [1,7,4,0,0,6,0,0,9,10,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x4d11ce61a58841842082102),(1666,p 0x4d11ce61a2108)] ?_
  decide +kernel

theorem step86429 : Forces 13 101 10 [1,7,4,0,0,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step147785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147786⟩, step147787⟩, True.intro⟩, step147788⟩, step147789⟩, True.intro⟩, step147790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86430 : Forces 13 101 10 [1,7,4,0,0,6,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step41872 : Forces 13 101 9 [1,7,4,0,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86425⟩, step86426⟩, True.intro⟩, step86427⟩, step86428⟩, step86429⟩, step86430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19034 : Forces 13 101 8 [1,7,4,0,0,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step41872
  decide +kernel

theorem step41873 : Forces 13 101 9 [1,0,4,7,0,6,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step41874 : Forces 13 101 9 [1,8,4,7,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step41875 : Forces 13 101 9 [1,0,4,7,8,6,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step86431 : Forces 13 101 10 [1,0,4,7,0,6,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step86432 : Forces 13 101 10 [1,9,4,7,0,6,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step86433 : Forces 13 101 10 [1,0,4,7,9,6,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step147791 : Forces 13 101 11 [1,0,4,7,0,6,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step147792 : Forces 13 101 11 [1,10,4,7,0,6,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147793 : Forces 13 101 11 [1,0,4,7,10,6,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step147794 : Forces 13 101 11 [1,0,4,7,0,6,8,9,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step318768 : Forces 13 101 13 [1,0,4,7,0,6,8,9,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step318769 : Forces 13 101 13 [1,12,4,7,0,6,8,9,0,10,3,2] [] Required := by
  refine collision 0 2 9 11 13 ?_
  decide +kernel

theorem step318770 : Forces 13 101 13 [1,0,4,7,12,6,8,9,0,10,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step318771 : Forces 13 101 13 [1,0,4,7,0,6,8,9,12,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314814a3122082)] ?_
  decide +kernel

theorem step225689 : Forces 13 101 12 [1,0,4,7,0,6,8,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step318768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318769⟩, True.intro⟩, True.intro⟩, step318770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147795 : Forces 13 101 11 [1,0,4,7,0,6,8,9,0,10,3,2] [] Required := by
  refine advance 2 4 ?_ step225689
  decide +kernel

theorem step86434 : Forces 13 101 10 [1,0,4,7,0,6,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147792⟩, True.intro⟩, True.intro⟩, step147793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147794⟩, step147795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86435 : Forces 13 101 10 [1,0,4,7,0,6,8,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step86436 : Forces 13 101 10 [1,0,4,7,0,6,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41876 : Forces 13 101 9 [1,0,4,7,0,6,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86432⟩, True.intro⟩, True.intro⟩, step86433⟩, True.intro⟩, True.intro⟩, step86434⟩, step86435⟩, step86436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86437 : Forces 13 101 10 [1,0,4,7,0,6,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step86438 : Forces 13 101 10 [1,9,4,7,0,6,0,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step86439 : Forces 13 101 10 [1,0,4,7,9,6,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step147796 : Forces 13 101 11 [1,0,4,7,0,6,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step147797 : Forces 13 101 11 [1,10,4,7,0,6,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147798 : Forces 13 101 11 [1,0,4,7,10,6,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step318772 : Forces 13 101 13 [1,0,4,7,0,6,9,8,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318773 : Forces 13 101 13 [1,12,4,7,0,6,9,8,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step318774 : Forces 13 101 13 [1,0,4,7,12,6,9,8,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step318775 : Forces 13 101 13 [1,0,4,7,0,6,9,8,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225690 : Forces 13 101 12 [1,0,4,7,0,6,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step318772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318773⟩, True.intro⟩, True.intro⟩, step318774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147799 : Forces 13 101 11 [1,0,4,7,0,6,9,8,10,0,3,2] [] Required := by
  refine advance 2 4 ?_ step225690
  decide +kernel

theorem step147800 : Forces 13 101 11 [1,0,4,7,0,6,9,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86440 : Forces 13 101 10 [1,0,4,7,0,6,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step147796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147797⟩, True.intro⟩, True.intro⟩, step147798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147799⟩, step147800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147801 : Forces 13 101 11 [1,0,4,7,0,6,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step147802 : Forces 13 101 11 [1,10,4,7,0,6,0,8,9,0,3,2] [] Required := by
  refine collision 0 2 2 4 11 ?_
  decide +kernel

theorem step147803 : Forces 13 101 11 [1,0,4,7,10,6,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step147804 : Forces 13 101 11 [1,0,4,7,0,6,10,8,9,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step147805 : Forces 13 101 11 [1,0,4,7,0,6,0,8,9,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step86441 : Forces 13 101 10 [1,0,4,7,0,6,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step147801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147802⟩, True.intro⟩, True.intro⟩, step147803⟩, True.intro⟩, step147804⟩, True.intro⟩, True.intro⟩, step147805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147806 : Forces 13 101 11 [1,0,4,7,0,6,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step147807 : Forces 13 101 11 [1,10,4,7,0,6,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step147808 : Forces 13 101 11 [1,0,4,7,10,6,0,8,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step387665 : Forces 13 101 14 [1,0,4,7,0,6,10,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387666 : Forces 13 101 14 [1,13,4,7,0,6,10,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step387667 : Forces 13 101 14 [1,0,4,7,13,6,10,8,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step387668 : Forces 13 101 14 [1,0,4,7,0,6,10,8,13,9,3,2] [] Required := by
  refine priced 10002 [(198,p 0x22414820a31a3082),(39,p 0x1e39481ca3162882),(237,p 0x1e314818a3162882),(40,p 0x1e314818a3122082),(277,p 0x1e314814a3122082),(39,p 0x1a314814a3122082),(296,p 0x1a294814a3122082),(317,p 0xd14a4122082)] ?_
  decide +kernel

theorem step318776 : Forces 13 101 13 [1,0,4,7,0,6,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step387665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387666⟩, True.intro⟩, True.intro⟩, step387667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225691 : Forces 13 101 12 [1,0,4,7,0,6,10,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step318776
  decide +kernel

theorem step147809 : Forces 13 101 11 [1,0,4,7,0,6,10,8,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step225691
  decide +kernel

theorem step147810 : Forces 13 101 11 [1,0,4,7,0,6,0,8,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step86442 : Forces 13 101 10 [1,0,4,7,0,6,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step147806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147807⟩, True.intro⟩, True.intro⟩, step147808⟩, True.intro⟩, step147809⟩, True.intro⟩, step147810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41877 : Forces 13 101 9 [1,0,4,7,0,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86438⟩, True.intro⟩, True.intro⟩, step86439⟩, True.intro⟩, step86440⟩, True.intro⟩, step86441⟩, step86442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41878 : Forces 13 101 9 [1,0,4,7,0,6,0,0,8,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d320e61a314818a3122082),(1,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step41879 : Forces 13 101 9 [1,0,4,7,0,6,0,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step19035 : Forces 13 101 8 [1,0,4,7,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41874⟩, True.intro⟩, True.intro⟩, step41875⟩, True.intro⟩, step41876⟩, step41877⟩, step41878⟩, step41879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41880 : Forces 13 101 9 [1,0,4,0,7,6,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step41881 : Forces 13 101 9 [1,8,4,0,7,6,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step41882 : Forces 13 101 9 [1,0,4,8,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step86443 : Forces 13 101 10 [1,0,4,0,7,6,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step86444 : Forces 13 101 10 [1,9,4,0,7,6,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step86445 : Forces 13 101 10 [1,0,4,9,7,6,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step147811 : Forces 13 101 11 [1,0,4,0,7,6,8,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step147812 : Forces 13 101 11 [1,10,4,0,7,6,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147813 : Forces 13 101 11 [1,0,4,10,7,6,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225692 : Forces 13 101 12 [1,0,4,0,7,6,8,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450807 : Forces 13 101 19 [1,11,4,0,7,6,8,9,10,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450808 : Forces 13 101 19 [1,11,4,18,7,6,8,9,10,0,3,2] [] Required := by
  refine collision 1 4 5 9 33 ?_
  decide +kernel

theorem step450809 : Forces 13 101 19 [1,11,4,0,7,6,8,9,10,18,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step450300 : Forces 13 101 18 [1,11,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step450807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448349 : Forces 13 101 17 [1,11,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step450300
  decide +kernel

theorem step441504 : Forces 13 101 16 [1,11,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448349
  decide +kernel

theorem step424516 : Forces 13 101 15 [1,11,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step441504
  decide +kernel

theorem step387669 : Forces 13 101 14 [1,11,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine advance 5 7 ?_ step424516
  decide +kernel

theorem step318777 : Forces 13 101 13 [1,11,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387669
  decide +kernel

theorem step225693 : Forces 13 101 12 [1,11,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine advance 0 2 ?_ step318777
  decide +kernel

theorem step225694 : Forces 13 101 12 [1,0,4,11,7,6,8,9,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step225695 : Forces 13 101 12 [1,0,4,0,7,6,8,9,10,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step147814 : Forces 13 101 11 [1,0,4,0,7,6,8,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step225692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225693⟩, True.intro⟩, step225694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147815 : Forces 13 101 11 [1,0,4,0,7,6,8,9,0,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86446 : Forces 13 101 10 [1,0,4,0,7,6,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step147811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147812⟩, True.intro⟩, step147813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147814⟩, step147815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147816 : Forces 13 101 11 [1,0,4,0,7,6,8,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147817 : Forces 13 101 11 [1,10,4,0,7,6,8,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step147818 : Forces 13 101 11 [1,0,4,10,7,6,8,0,9,0,3,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step225696 : Forces 13 101 12 [1,0,4,0,7,6,8,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450301 : Forces 13 101 18 [1,11,4,0,7,6,8,10,9,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450302 : Forces 13 101 18 [1,11,4,17,7,6,8,10,9,0,3,2] [] Required := by
  refine collision 0 4 5 9 33 ?_
  decide +kernel

theorem step450303 : Forces 13 101 18 [1,11,4,0,7,6,8,10,9,17,3,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step448350 : Forces 13 101 17 [1,11,4,0,7,6,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step450301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441505 : Forces 13 101 16 [1,11,4,0,7,6,8,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448350
  decide +kernel

theorem step424517 : Forces 13 101 15 [1,11,4,0,7,6,8,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step441505
  decide +kernel

theorem step387670 : Forces 13 101 14 [1,11,4,0,7,6,8,10,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step424517
  decide +kernel

theorem step318778 : Forces 13 101 13 [1,11,4,0,7,6,8,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387670
  decide +kernel

theorem step225697 : Forces 13 101 12 [1,11,4,0,7,6,8,10,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step318778
  decide +kernel

theorem step225698 : Forces 13 101 12 [1,0,4,11,7,6,8,10,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step225699 : Forces 13 101 12 [1,0,4,0,7,6,8,10,9,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step147819 : Forces 13 101 11 [1,0,4,0,7,6,8,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step225696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225697⟩, True.intro⟩, step225698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147820 : Forces 13 101 11 [1,0,4,0,7,6,8,0,9,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86447 : Forces 13 101 10 [1,0,4,0,7,6,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step147816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147817⟩, True.intro⟩, step147818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147819⟩, True.intro⟩, step147820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86448 : Forces 13 101 10 [1,0,4,0,7,6,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step41883 : Forces 13 101 9 [1,0,4,0,7,6,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86444⟩, True.intro⟩, step86445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86446⟩, step86447⟩, step86448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86449 : Forces 13 101 10 [1,0,4,0,7,6,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step86450 : Forces 13 101 10 [1,9,4,0,7,6,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step86451 : Forces 13 101 10 [1,0,4,9,7,6,0,8,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step147821 : Forces 13 101 11 [1,0,4,0,7,6,9,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step147822 : Forces 13 101 11 [1,10,4,0,7,6,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147823 : Forces 13 101 11 [1,0,4,10,7,6,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step225700 : Forces 13 101 12 [1,0,4,0,7,6,9,8,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225701 : Forces 13 101 12 [1,11,4,0,7,6,9,8,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225702 : Forces 13 101 12 [1,0,4,11,7,6,9,8,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step225703 : Forces 13 101 12 [1,0,4,0,7,6,9,8,10,11,3,2] [] Required := by
  refine priced 18 [(1,p 0xf1483162882),(1,p 0xd1083122082),(1,p 0x14840e1882)] ?_
  decide +kernel

theorem step147824 : Forces 13 101 11 [1,0,4,0,7,6,9,8,10,0,3,2] [] Required := by
  refine splitGap ?_ step225700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225701⟩, True.intro⟩, step225702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147825 : Forces 13 101 11 [1,0,4,0,7,6,9,8,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86452 : Forces 13 101 10 [1,0,4,0,7,6,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step147821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147822⟩, True.intro⟩, step147823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147824⟩, step147825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147826 : Forces 13 101 11 [1,0,4,0,7,6,0,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step318779 : Forces 13 101 13 [1,10,4,0,7,6,0,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318780 : Forces 13 101 13 [1,10,4,12,7,6,0,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448351 : Forces 13 101 17 [1,10,4,0,7,6,12,8,9,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448352 : Forces 13 101 17 [1,10,4,16,7,6,12,8,9,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step448353 : Forces 13 101 17 [1,10,4,0,7,6,12,8,9,16,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step441506 : Forces 13 101 16 [1,10,4,0,7,6,12,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step448351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448352⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424518 : Forces 13 101 15 [1,10,4,0,7,6,12,8,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441506
  decide +kernel

theorem step387671 : Forces 13 101 14 [1,10,4,0,7,6,12,8,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424518
  decide +kernel

theorem step318781 : Forces 13 101 13 [1,10,4,0,7,6,12,8,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387671
  decide +kernel

theorem step318782 : Forces 13 101 13 [1,10,4,0,7,6,0,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225704 : Forces 13 101 12 [1,10,4,0,7,6,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step318779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318780⟩, True.intro⟩, True.intro⟩, step318781⟩, True.intro⟩, True.intro⟩, step318782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147827 : Forces 13 101 11 [1,10,4,0,7,6,0,8,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225704
  decide +kernel

theorem step147828 : Forces 13 101 11 [1,0,4,10,7,6,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step225705 : Forces 13 101 12 [1,0,4,0,7,6,10,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225706 : Forces 13 101 12 [1,11,4,0,7,6,10,8,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step225707 : Forces 13 101 12 [1,0,4,11,7,6,10,8,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step225708 : Forces 13 101 12 [1,0,4,0,7,6,10,8,9,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147829 : Forces 13 101 11 [1,0,4,0,7,6,10,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step225705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225706⟩, True.intro⟩, step225707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147830 : Forces 13 101 11 [1,0,4,0,7,6,0,8,9,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86453 : Forces 13 101 10 [1,0,4,0,7,6,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step147826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147827⟩, True.intro⟩, step147828⟩, True.intro⟩, True.intro⟩, step147829⟩, True.intro⟩, True.intro⟩, step147830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147831 : Forces 13 101 11 [1,0,4,0,7,6,0,8,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step147832 : Forces 13 101 11 [1,10,4,0,7,6,0,8,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step147833 : Forces 13 101 11 [1,0,4,10,7,6,0,8,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step225709 : Forces 13 101 12 [1,0,4,0,7,6,10,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step225710 : Forces 13 101 12 [1,11,4,0,7,6,10,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225711 : Forces 13 101 12 [1,0,4,11,7,6,10,8,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step225712 : Forces 13 101 12 [1,0,4,0,7,6,10,8,11,9,3,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step147834 : Forces 13 101 11 [1,0,4,0,7,6,10,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step225709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225710⟩, True.intro⟩, step225711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147835 : Forces 13 101 11 [1,0,4,0,7,6,0,8,10,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86454 : Forces 13 101 10 [1,0,4,0,7,6,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step147831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147832⟩, True.intro⟩, step147833⟩, True.intro⟩, True.intro⟩, step147834⟩, True.intro⟩, step147835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41884 : Forces 13 101 9 [1,0,4,0,7,6,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86450⟩, True.intro⟩, step86451⟩, True.intro⟩, True.intro⟩, step86452⟩, True.intro⟩, step86453⟩, step86454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86455 : Forces 13 101 10 [1,0,4,0,7,6,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step86456 : Forces 13 101 10 [1,9,4,0,7,6,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step86457 : Forces 13 101 10 [1,0,4,9,7,6,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step147836 : Forces 13 101 11 [1,0,4,0,7,6,9,0,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step147837 : Forces 13 101 11 [1,10,4,0,7,6,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step147838 : Forces 13 101 11 [1,0,4,10,7,6,9,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step225713 : Forces 13 101 12 [1,0,4,0,7,6,9,10,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225714 : Forces 13 101 12 [1,11,4,0,7,6,9,10,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225715 : Forces 13 101 12 [1,0,4,11,7,6,9,10,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step225716 : Forces 13 101 12 [1,0,4,0,7,6,9,10,8,11,3,2] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step147839 : Forces 13 101 11 [1,0,4,0,7,6,9,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step225713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225714⟩, True.intro⟩, step225715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147840 : Forces 13 101 11 [1,0,4,0,7,6,9,0,8,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86458 : Forces 13 101 10 [1,0,4,0,7,6,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step147836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147837⟩, True.intro⟩, step147838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147839⟩, True.intro⟩, step147840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147841 : Forces 13 101 11 [1,0,4,0,7,6,0,9,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step318783 : Forces 13 101 13 [1,10,4,0,7,6,0,9,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318784 : Forces 13 101 13 [1,10,4,12,7,6,0,9,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448354 : Forces 13 101 17 [1,10,4,0,7,6,12,9,8,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448355 : Forces 13 101 17 [1,10,4,16,7,6,12,9,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step448356 : Forces 13 101 17 [1,10,4,0,7,6,12,9,8,16,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step441507 : Forces 13 101 16 [1,10,4,0,7,6,12,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step448354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424519 : Forces 13 101 15 [1,10,4,0,7,6,12,9,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441507
  decide +kernel

theorem step387672 : Forces 13 101 14 [1,10,4,0,7,6,12,9,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424519
  decide +kernel

theorem step318785 : Forces 13 101 13 [1,10,4,0,7,6,12,9,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step387672
  decide +kernel

theorem step318786 : Forces 13 101 13 [1,10,4,0,7,6,0,9,8,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step225717 : Forces 13 101 12 [1,10,4,0,7,6,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step318783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318784⟩, True.intro⟩, True.intro⟩, step318785⟩, True.intro⟩, True.intro⟩, step318786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147842 : Forces 13 101 11 [1,10,4,0,7,6,0,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step225717
  decide +kernel

theorem step147843 : Forces 13 101 11 [1,0,4,10,7,6,0,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step225718 : Forces 13 101 12 [1,0,4,0,7,6,10,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step225719 : Forces 13 101 12 [1,11,4,0,7,6,10,9,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step225720 : Forces 13 101 12 [1,0,4,11,7,6,10,9,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step225721 : Forces 13 101 12 [1,0,4,0,7,6,10,9,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147844 : Forces 13 101 11 [1,0,4,0,7,6,10,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step225718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225719⟩, True.intro⟩, step225720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147845 : Forces 13 101 11 [1,0,4,0,7,6,0,9,8,10,3,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step86459 : Forces 13 101 10 [1,0,4,0,7,6,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step147841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step147842⟩, True.intro⟩, step147843⟩, True.intro⟩, True.intro⟩, step147844⟩, True.intro⟩, True.intro⟩, step147845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86460 : Forces 13 101 10 [1,0,4,0,7,6,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step41885 : Forces 13 101 9 [1,0,4,0,7,6,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step86455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86456⟩, True.intro⟩, step86457⟩, True.intro⟩, True.intro⟩, step86458⟩, step86459⟩, True.intro⟩, step86460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41886 : Forces 13 101 9 [1,0,4,0,7,6,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step19036 : Forces 13 101 8 [1,0,4,0,7,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41881⟩, True.intro⟩, step41882⟩, True.intro⟩, True.intro⟩, step41883⟩, step41884⟩, step41885⟩, step41886⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
