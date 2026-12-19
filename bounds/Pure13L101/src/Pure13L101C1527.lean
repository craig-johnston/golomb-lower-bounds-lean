import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19017 : Forces 13 101 8 [1,0,4,6,0,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a2394814a3162882),(1,p 0x6594d344f18a4122082),(1,p 0x6534d13cd14a40e1882)] ?_
  decide +kernel

theorem step19018 : Forces 13 101 8 [1,7,4,6,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step19019 : Forces 13 101 8 [1,0,4,6,7,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x6596594c8314418820c3162882),(162,p 0x65965544831439881cc3162882),(887,p 0x659553447314318818c3162882),(80,p 0x65345118c60e1882)] ?_
  decide +kernel

theorem step41815 : Forces 13 101 9 [1,0,4,6,0,7,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step41816 : Forces 13 101 9 [1,8,4,6,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step41817 : Forces 13 101 9 [1,0,4,6,8,7,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step86276 : Forces 13 101 10 [1,0,4,6,0,7,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step86277 : Forces 13 101 10 [1,9,4,6,0,7,8,0,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step86278 : Forces 13 101 10 [1,0,4,6,9,7,8,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step225483 : Forces 13 101 12 [1,0,4,6,0,7,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step225484 : Forces 13 101 12 [1,11,4,6,0,7,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step225485 : Forces 13 101 12 [1,0,4,6,11,7,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step318635 : Forces 13 101 13 [1,0,4,6,0,7,8,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318636 : Forces 13 101 13 [1,12,4,6,0,7,8,9,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step318637 : Forces 13 101 13 [1,0,4,6,12,7,8,9,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step318638 : Forces 13 101 13 [1,0,4,6,0,7,8,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225486 : Forces 13 101 12 [1,0,4,6,0,7,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step318635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318636⟩, True.intro⟩, True.intro⟩, step318637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318639 : Forces 13 101 13 [1,0,4,6,0,7,8,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step318640 : Forces 13 101 13 [1,12,4,6,0,7,8,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step318641 : Forces 13 101 13 [1,0,4,6,12,7,8,9,0,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step318642 : Forces 13 101 13 [1,0,4,6,0,7,8,9,12,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314814a3122082)] ?_
  decide +kernel

theorem step225487 : Forces 13 101 12 [1,0,4,6,0,7,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step318639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318640⟩, True.intro⟩, True.intro⟩, step318641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147595 : Forces 13 101 11 [1,0,4,6,0,7,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step225483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225484⟩, True.intro⟩, True.intro⟩, step225485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225486⟩, step225487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86279 : Forces 13 101 10 [1,0,4,6,0,7,8,9,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step147595
  decide +kernel

theorem step86280 : Forces 13 101 10 [1,0,4,6,0,7,8,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e314814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step86281 : Forces 13 101 10 [1,0,4,6,0,7,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(556,p 0xcaa4a0e21061e314818a3122082),(277,p 0xcaa4a0e21061e314814a3122082),(556,p 0xca6420e21061e314814a3122082),(278,p 0xca6420e21061a294814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step41818 : Forces 13 101 9 [1,0,4,6,0,7,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86277⟩, True.intro⟩, True.intro⟩, step86278⟩, True.intro⟩, True.intro⟩, step86279⟩, step86280⟩, step86281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86282 : Forces 13 101 10 [1,0,4,6,0,7,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step86283 : Forces 13 101 10 [1,9,4,6,0,7,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step86284 : Forces 13 101 10 [1,0,4,6,9,7,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step225488 : Forces 13 101 12 [1,0,4,6,0,7,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step225489 : Forces 13 101 12 [1,11,4,6,0,7,9,8,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step225490 : Forces 13 101 12 [1,0,4,6,11,7,9,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step318643 : Forces 13 101 13 [1,0,4,6,0,7,9,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318644 : Forces 13 101 13 [1,12,4,6,0,7,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step318645 : Forces 13 101 13 [1,0,4,6,12,7,9,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step318646 : Forces 13 101 13 [1,0,4,6,0,7,9,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step225491 : Forces 13 101 12 [1,0,4,6,0,7,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step318643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318644⟩, True.intro⟩, True.intro⟩, step318645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225492 : Forces 13 101 12 [1,0,4,6,0,7,9,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147596 : Forces 13 101 11 [1,0,4,6,0,7,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step225488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225489⟩, True.intro⟩, True.intro⟩, step225490⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225491⟩, step225492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86285 : Forces 13 101 10 [1,0,4,6,0,7,9,8,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step147596
  decide +kernel

theorem step86286 : Forces 13 101 10 [1,0,4,6,0,7,0,8,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x19314914a41324e61e314818a3122082),(834,p 0xc96a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step86287 : Forces 13 101 10 [1,0,4,6,0,7,0,8,0,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0xc96941320e61e314818a3122082),(416,p 0xc94941120e61e314818a3122082),(834,p 0xc92941120e61a314814a3122082),(2083,p 0x39ce)] ?_
  decide +kernel

theorem step41819 : Forces 13 101 9 [1,0,4,6,0,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86283⟩, True.intro⟩, True.intro⟩, step86284⟩, True.intro⟩, step86285⟩, True.intro⟩, step86286⟩, step86287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41820 : Forces 13 101 9 [1,0,4,6,0,7,0,0,8,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d320e61a314818a3122082),(1,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step41821 : Forces 13 101 9 [1,0,4,6,0,7,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1955320e61e314818a3122082),(834,p 0x194d120e61a314814a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step19020 : Forces 13 101 8 [1,0,4,6,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41816⟩, True.intro⟩, True.intro⟩, step41817⟩, True.intro⟩, step41818⟩, step41819⟩, step41820⟩, step41821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41822 : Forces 13 101 9 [1,0,4,6,0,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step41823 : Forces 13 101 9 [1,8,4,6,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step41824 : Forces 13 101 9 [1,0,4,6,8,0,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step86288 : Forces 13 101 10 [1,0,4,6,0,8,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step86289 : Forces 13 101 10 [1,9,4,6,0,8,7,0,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step86290 : Forces 13 101 10 [1,0,4,6,9,8,7,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step225493 : Forces 13 101 12 [1,0,4,6,0,8,7,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step225494 : Forces 13 101 12 [1,11,4,6,0,8,7,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225495 : Forces 13 101 12 [1,0,4,6,11,8,7,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step318647 : Forces 13 101 13 [1,0,4,6,0,8,7,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318648 : Forces 13 101 13 [1,12,4,6,0,8,7,9,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step318649 : Forces 13 101 13 [1,0,4,6,12,8,7,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step318650 : Forces 13 101 13 [1,0,4,6,0,8,7,9,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step225496 : Forces 13 101 12 [1,0,4,6,0,8,7,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step318647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318648⟩, True.intro⟩, True.intro⟩, step318649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225497 : Forces 13 101 12 [1,0,4,6,0,8,7,9,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step147597 : Forces 13 101 11 [1,0,4,6,0,8,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step225493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225494⟩, True.intro⟩, True.intro⟩, step225495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225496⟩, step225497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86291 : Forces 13 101 10 [1,0,4,6,0,8,7,9,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step147597
  decide +kernel

theorem step86292 : Forces 13 101 10 [1,0,4,6,0,8,7,0,9,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e314814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step86293 : Forces 13 101 10 [1,0,4,6,0,8,7,0,0,9,3,2] [] Required := by
  refine priced 10002 [(556,p 0xcaa4a0e21061e314818a3122082),(277,p 0xcaa4a0e21061e314814a3122082),(556,p 0xca6420e21061e314814a3122082),(278,p 0xca6420e21061a294814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step41825 : Forces 13 101 9 [1,0,4,6,0,8,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step86288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86289⟩, True.intro⟩, True.intro⟩, step86290⟩, True.intro⟩, True.intro⟩, step86291⟩, step86292⟩, step86293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86294 : Forces 13 101 10 [1,0,4,6,0,0,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step86295 : Forces 13 101 10 [1,9,4,6,0,0,7,8,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step86296 : Forces 13 101 10 [1,0,4,6,9,0,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step225498 : Forces 13 101 12 [1,0,4,6,0,9,7,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step225499 : Forces 13 101 12 [1,11,4,6,0,9,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step225500 : Forces 13 101 12 [1,0,4,6,11,9,7,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step318651 : Forces 13 101 13 [1,0,4,6,0,9,7,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318652 : Forces 13 101 13 [1,12,4,6,0,9,7,8,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step318653 : Forces 13 101 13 [1,0,4,6,12,9,7,8,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step318654 : Forces 13 101 13 [1,0,4,6,0,9,7,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step225501 : Forces 13 101 12 [1,0,4,6,0,9,7,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step318651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318652⟩, True.intro⟩, True.intro⟩, step318653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225502 : Forces 13 101 12 [1,0,4,6,0,9,7,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step147598 : Forces 13 101 11 [1,0,4,6,0,9,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step225498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225499⟩, True.intro⟩, True.intro⟩, step225500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225501⟩, step225502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86297 : Forces 13 101 10 [1,0,4,6,0,9,7,8,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step147598
  decide +kernel

theorem step86298 : Forces 13 101 10 [1,0,4,6,0,0,7,8,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c9a239481ca3162882),(2,p 0x64b52489a294814a3122082),(1,p 0x318c)] ?_
  decide +kernel

theorem step225503 : Forces 13 101 12 [1,0,4,6,0,0,7,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a2394814a3162882),(1,p 0x6494a04a4e44f18a4122082),(1,p 0x264a503cd14a40e1882)] ?_
  decide +kernel

theorem step225504 : Forces 13 101 12 [1,11,4,6,0,0,7,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225505 : Forces 13 101 12 [1,0,4,6,11,0,7,8,0,9,3,2] [] Required := by
  refine priced 40 [(3,p 0x64c4a05a4e44831439881cc3162882),(3,p 0x992940f18c50e1882),(1,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step387581 : Forces 13 101 14 [1,0,4,6,0,11,7,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387582 : Forces 13 101 14 [1,13,4,6,0,11,7,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step387583 : Forces 13 101 14 [1,0,4,6,13,11,7,8,0,9,3,2] [] Required := by
  refine priced 10001 [(471,p 0x64c4a05a4e2526162882),(117,p 0x325a502527162082),(236,p 0x324a502527122082),(117,p 0x192528122082),(353,p 0x172528122082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step387584 : Forces 13 101 14 [1,0,4,6,0,11,7,8,13,9,3,2] [] Required := by
  refine priced 10 [(1,p 0x1e294814a3122082),(1,p 0x1e294814a30e1882)] ?_
  decide +kernel

theorem step318655 : Forces 13 101 13 [1,0,4,6,0,11,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step387581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387582⟩, True.intro⟩, True.intro⟩, step387583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225506 : Forces 13 101 12 [1,0,4,6,0,11,7,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step318655
  decide +kernel

theorem step225507 : Forces 13 101 12 [1,0,4,6,0,0,7,8,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step147599 : Forces 13 101 11 [1,0,4,6,0,0,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step225503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225504⟩, True.intro⟩, True.intro⟩, step225505⟩, step225506⟩, True.intro⟩, True.intro⟩, step225507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86299 : Forces 13 101 10 [1,0,4,6,0,0,7,8,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step147599
  decide +kernel

theorem step41826 : Forces 13 101 9 [1,0,4,6,0,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step86294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86295⟩, True.intro⟩, True.intro⟩, step86296⟩, step86297⟩, True.intro⟩, True.intro⟩, step86298⟩, step86299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41827 : Forces 13 101 9 [1,0,4,6,0,0,7,0,8,0,3,2] [] Required := by
  refine priced 10005 [(313,p 0x32629264a41c9a239481ca3162882),(312,p 0x3262924c941c99e314814a3122082),(312,p 0x3262924c941c89e314814a3122082),(626,p 0x325a924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step41828 : Forces 13 101 9 [1,0,4,6,0,0,7,0,0,8,3,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c41c9a239481ca3162882),(588,p 0x1954941c89e314818a3122082),(294,p 0x194c841c89a294814a3122082),(589,p 0x9a2420e3cb14a40e1882),(294,p 0x8420318c)] ?_
  decide +kernel

theorem step19021 : Forces 13 101 8 [1,0,4,6,0,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step41822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41823⟩, True.intro⟩, True.intro⟩, step41824⟩, step41825⟩, True.intro⟩, step41826⟩, step41827⟩, step41828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41829 : Forces 13 101 9 [1,0,4,6,0,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step41830 : Forces 13 101 9 [1,8,4,6,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step41831 : Forces 13 101 9 [1,0,4,6,8,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step86300 : Forces 13 101 10 [1,0,4,6,0,8,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step86301 : Forces 13 101 10 [1,9,4,6,0,8,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step86302 : Forces 13 101 10 [1,0,4,6,9,8,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step225508 : Forces 13 101 12 [1,0,4,6,0,8,9,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step225509 : Forces 13 101 12 [1,11,4,6,0,8,9,7,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step225510 : Forces 13 101 12 [1,0,4,6,11,8,9,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step318656 : Forces 13 101 13 [1,0,4,6,0,8,9,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318657 : Forces 13 101 13 [1,12,4,6,0,8,9,7,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step318658 : Forces 13 101 13 [1,0,4,6,12,8,9,7,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step318659 : Forces 13 101 13 [1,0,4,6,0,8,9,7,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225511 : Forces 13 101 12 [1,0,4,6,0,8,9,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step318656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318657⟩, True.intro⟩, True.intro⟩, step318658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225512 : Forces 13 101 12 [1,0,4,6,0,8,9,7,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step147600 : Forces 13 101 11 [1,0,4,6,0,8,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step225508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225509⟩, True.intro⟩, True.intro⟩, step225510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225511⟩, step225512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86303 : Forces 13 101 10 [1,0,4,6,0,8,9,7,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step147600
  decide +kernel

theorem step86304 : Forces 13 101 10 [1,0,4,6,0,8,0,7,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x19314914a41324e61e314818a3122082),(834,p 0xc96a49320e61a314814a3122082)] ?_
  decide +kernel

theorem step86305 : Forces 13 101 10 [1,0,4,6,0,8,0,7,0,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0xc96941320e61e314818a3122082),(416,p 0xc94941120e61e314818a3122082),(834,p 0xc92941120e61a314814a3122082),(2083,p 0x39ce)] ?_
  decide +kernel

theorem step41832 : Forces 13 101 9 [1,0,4,6,0,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86301⟩, True.intro⟩, True.intro⟩, step86302⟩, True.intro⟩, step86303⟩, True.intro⟩, step86304⟩, step86305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86306 : Forces 13 101 10 [1,0,4,6,0,0,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step86307 : Forces 13 101 10 [1,9,4,6,0,0,8,7,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step86308 : Forces 13 101 10 [1,0,4,6,9,0,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step225513 : Forces 13 101 12 [1,0,4,6,0,9,8,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step225514 : Forces 13 101 12 [1,11,4,6,0,9,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step225515 : Forces 13 101 12 [1,0,4,6,11,9,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step318660 : Forces 13 101 13 [1,0,4,6,0,9,8,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step318661 : Forces 13 101 13 [1,12,4,6,0,9,8,7,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step318662 : Forces 13 101 13 [1,0,4,6,12,9,8,7,11,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step318663 : Forces 13 101 13 [1,0,4,6,0,9,8,7,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step225516 : Forces 13 101 12 [1,0,4,6,0,9,8,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step318660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318661⟩, True.intro⟩, True.intro⟩, step318662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318664 : Forces 13 101 13 [1,0,4,6,0,9,8,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step318665 : Forces 13 101 13 [1,12,4,6,0,9,8,7,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step318666 : Forces 13 101 13 [1,0,4,6,12,9,8,7,0,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step318667 : Forces 13 101 13 [1,0,4,6,0,9,8,7,12,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314814a3122082)] ?_
  decide +kernel

theorem step225517 : Forces 13 101 12 [1,0,4,6,0,9,8,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step318664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318665⟩, True.intro⟩, True.intro⟩, step318666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147601 : Forces 13 101 11 [1,0,4,6,0,9,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step225513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225514⟩, True.intro⟩, True.intro⟩, step225515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225516⟩, step225517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86309 : Forces 13 101 10 [1,0,4,6,0,9,8,7,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step147601
  decide +kernel

theorem step86310 : Forces 13 101 10 [1,0,4,6,0,0,8,7,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c9a239481ca3162882),(2,p 0x64b52489a294814a3122082),(1,p 0x318c)] ?_
  decide +kernel

theorem step225518 : Forces 13 101 12 [1,0,4,6,0,0,8,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a2394814a3162882),(1,p 0x6494a04a4e44f18a4122082),(1,p 0x264a503cd14a40e1882)] ?_
  decide +kernel

theorem step225519 : Forces 13 101 12 [1,11,4,6,0,0,8,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step225520 : Forces 13 101 12 [1,0,4,6,11,0,8,7,0,9,3,2] [] Required := by
  refine priced 40 [(3,p 0x64c4a05a4e44831439881cc3162882),(3,p 0x992940f18c50e1882),(1,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step387585 : Forces 13 101 14 [1,0,4,6,0,11,8,7,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387586 : Forces 13 101 14 [1,13,4,6,0,11,8,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step387587 : Forces 13 101 14 [1,0,4,6,13,11,8,7,0,9,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step387588 : Forces 13 101 14 [1,0,4,6,0,11,8,7,13,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step318668 : Forces 13 101 13 [1,0,4,6,0,11,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step387585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387586⟩, True.intro⟩, True.intro⟩, step387587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step225521 : Forces 13 101 12 [1,0,4,6,0,11,8,7,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step318668
  decide +kernel

theorem step225522 : Forces 13 101 12 [1,0,4,6,0,0,8,7,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step147602 : Forces 13 101 11 [1,0,4,6,0,0,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step225518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step225519⟩, True.intro⟩, True.intro⟩, step225520⟩, step225521⟩, True.intro⟩, True.intro⟩, step225522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86311 : Forces 13 101 10 [1,0,4,6,0,0,8,7,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step147602
  decide +kernel

theorem step41833 : Forces 13 101 9 [1,0,4,6,0,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step86306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86307⟩, True.intro⟩, True.intro⟩, step86308⟩, step86309⟩, True.intro⟩, True.intro⟩, step86310⟩, step86311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41834 : Forces 13 101 9 [1,0,4,6,0,0,0,7,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x3262923148269a2394818a3162882),(357,p 0x32629231482699e314818a3162882),(715,p 0x192d492689a294814a3122082),(714,p 0x1e318c)] ?_
  decide +kernel

theorem step41835 : Forces 13 101 9 [1,0,4,6,0,0,0,7,0,8,3,2] [] Required := by
  refine priced 10003 [(667,p 0x1931282689e314818a3122082),(1000,p 0x1725282289a294814a3122082),(1333,p 0x79a294a)] ?_
  decide +kernel

theorem step19022 : Forces 13 101 8 [1,0,4,6,0,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step41829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41830⟩, True.intro⟩, True.intro⟩, step41831⟩, step41832⟩, step41833⟩, True.intro⟩, step41834⟩, step41835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19023 : Forces 13 101 8 [1,0,4,6,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(192,p 0x64c524ca69a239481ca3162882),(193,p 0x64c524ca69a2394818a3162882),(961,p 0x64c5249a689a314814a3122082),(192,p 0x64a5249a689a294814a3122082),(385,p 0x89e318c)] ?_
  decide +kernel

theorem step19024 : Forces 13 101 8 [1,0,4,6,0,0,0,0,0,7,3,2] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step8752 : Forces 13 101 7 [1,0,4,6,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19018⟩, True.intro⟩, True.intro⟩, step19019⟩, step19020⟩, step19021⟩, step19022⟩, step19023⟩, step19024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19025 : Forces 13 101 8 [1,0,4,0,6,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

end Pure13L101
