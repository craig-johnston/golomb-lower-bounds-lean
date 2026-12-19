import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19074 : Forces 13 101 8 [1,0,6,4,0,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a2394814a3162882),(1,p 0x6594d344f18a4122082),(1,p 0x6534d13cd14a40e1882)] ?_
  decide +kernel

theorem step19075 : Forces 13 101 8 [1,7,6,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step19076 : Forces 13 101 8 [1,0,6,4,7,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x6596594c8314418820c3162882),(162,p 0x65965544831439881cc3162882),(887,p 0x659553447314318818c3162882),(80,p 0x65345118c60e1882)] ?_
  decide +kernel

theorem step42073 : Forces 13 101 9 [1,0,6,4,0,7,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e622394814a3162882),(1,p 0x32ca6990730f18a4122082),(1,p 0x329a688e730d14a40e1882)] ?_
  decide +kernel

theorem step42074 : Forces 13 101 9 [1,8,6,4,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step42075 : Forces 13 101 9 [1,0,6,4,8,7,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step87007 : Forces 13 101 10 [1,0,6,4,0,7,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step87008 : Forces 13 101 10 [1,9,6,4,0,7,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step87009 : Forces 13 101 10 [1,0,6,4,9,7,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step226700 : Forces 13 101 12 [1,0,6,4,0,7,8,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step226701 : Forces 13 101 12 [1,11,6,4,0,7,8,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step226702 : Forces 13 101 12 [1,0,6,4,11,7,8,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step319711 : Forces 13 101 13 [1,0,6,4,0,7,8,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319712 : Forces 13 101 13 [1,12,6,4,0,7,8,9,11,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x325a923462902946)] ?_
  decide +kernel

theorem step319713 : Forces 13 101 13 [1,0,6,4,12,7,8,9,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step319714 : Forces 13 101 13 [1,0,6,4,0,7,8,9,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226703 : Forces 13 101 12 [1,0,6,4,0,7,8,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319712⟩, True.intro⟩, True.intro⟩, step319713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319715 : Forces 13 101 13 [1,0,6,4,0,7,8,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step319716 : Forces 13 101 13 [1,12,6,4,0,7,8,9,0,11,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x29291a3148),(3333,p 0xa4a4294a)] ?_
  decide +kernel

theorem step319717 : Forces 13 101 13 [1,0,6,4,12,7,8,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319718 : Forces 13 101 13 [1,0,6,4,0,7,8,9,12,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314814a3122082)] ?_
  decide +kernel

theorem step226704 : Forces 13 101 12 [1,0,6,4,0,7,8,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step319715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319716⟩, True.intro⟩, True.intro⟩, step319717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148778 : Forces 13 101 11 [1,0,6,4,0,7,8,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226701⟩, True.intro⟩, True.intro⟩, step226702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226703⟩, step226704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87010 : Forces 13 101 10 [1,0,6,4,0,7,8,9,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148778
  decide +kernel

theorem step87011 : Forces 13 101 10 [1,0,6,4,0,7,8,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step87012 : Forces 13 101 10 [1,0,6,4,0,7,8,0,0,9,3,2] [] Required := by
  refine priced 10002 [(556,p 0xcaa4a0e21061e314818a3122082),(277,p 0xcaa4a0e21061e314814a3122082),(556,p 0xca6420e21061e314814a3122082),(278,p 0xca6420e21061a294814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step42076 : Forces 13 101 9 [1,0,6,4,0,7,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87008⟩, True.intro⟩, True.intro⟩, step87009⟩, True.intro⟩, True.intro⟩, step87010⟩, step87011⟩, step87012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87013 : Forces 13 101 10 [1,0,6,4,0,7,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step87014 : Forces 13 101 10 [1,9,6,4,0,7,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step87015 : Forces 13 101 10 [1,0,6,4,9,7,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step226705 : Forces 13 101 12 [1,0,6,4,0,7,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step226706 : Forces 13 101 12 [1,11,6,4,0,7,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step226707 : Forces 13 101 12 [1,0,6,4,11,7,9,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step319719 : Forces 13 101 13 [1,0,6,4,0,7,9,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319720 : Forces 13 101 13 [1,12,6,4,0,7,9,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319721 : Forces 13 101 13 [1,0,6,4,12,7,9,8,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step319722 : Forces 13 101 13 [1,0,6,4,0,7,9,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226708 : Forces 13 101 12 [1,0,6,4,0,7,9,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step319719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319720⟩, True.intro⟩, True.intro⟩, step319721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226709 : Forces 13 101 12 [1,0,6,4,0,7,9,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148779 : Forces 13 101 11 [1,0,6,4,0,7,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226706⟩, True.intro⟩, True.intro⟩, step226707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226708⟩, step226709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87016 : Forces 13 101 10 [1,0,6,4,0,7,9,8,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148779
  decide +kernel

theorem step87017 : Forces 13 101 10 [1,0,6,4,0,7,0,8,9,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x19314918a41324e61e314818a3162882),(1000,p 0x19314914a41324e61e314818a3122082),(667,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step87018 : Forces 13 101 10 [1,0,6,4,0,7,0,8,0,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0xc96941320e61e314818a3122082),(416,p 0xc94941120e61e314818a3122082),(834,p 0xc92941120e61a314814a3122082),(2083,p 0x39ce)] ?_
  decide +kernel

theorem step42077 : Forces 13 101 9 [1,0,6,4,0,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87014⟩, True.intro⟩, True.intro⟩, step87015⟩, True.intro⟩, step87016⟩, True.intro⟩, step87017⟩, step87018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42078 : Forces 13 101 9 [1,0,6,4,0,7,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(870,p 0x32629255324e61e314818a3122082),(217,p 0x3262924d324e61e314818a3122082),(435,p 0x3262924d320e61a314814a3122082),(217,p 0x2639ce14a50e1882)] ?_
  decide +kernel

theorem step42079 : Forces 13 101 9 [1,0,6,4,0,7,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61a314818a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step19077 : Forces 13 101 8 [1,0,6,4,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42074⟩, True.intro⟩, True.intro⟩, step42075⟩, True.intro⟩, step42076⟩, step42077⟩, step42078⟩, step42079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42080 : Forces 13 101 9 [1,0,6,4,0,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42081 : Forces 13 101 9 [1,8,6,4,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step42082 : Forces 13 101 9 [1,0,6,4,8,0,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(490,p 0x32cb25a0e44831439881cc3162882),(686,p 0x32ca64a0e447314318818c3162882),(99,p 0xcae990838f18c5122082)] ?_
  decide +kernel

theorem step87019 : Forces 13 101 10 [1,0,6,4,0,8,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step87020 : Forces 13 101 10 [1,9,6,4,0,8,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step87021 : Forces 13 101 10 [1,0,6,4,9,8,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step226710 : Forces 13 101 12 [1,0,6,4,0,8,7,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step226711 : Forces 13 101 12 [1,11,6,4,0,8,7,9,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step226712 : Forces 13 101 12 [1,0,6,4,11,8,7,9,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step319723 : Forces 13 101 13 [1,0,6,4,0,8,7,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319724 : Forces 13 101 13 [1,12,6,4,0,8,7,9,11,0,3,2] [] Required := by
  refine priced 5 [(1,p 0x325a923462902946)] ?_
  decide +kernel

theorem step319725 : Forces 13 101 13 [1,0,6,4,12,8,7,9,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step319726 : Forces 13 101 13 [1,0,6,4,0,8,7,9,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step226713 : Forces 13 101 12 [1,0,6,4,0,8,7,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step319723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319724⟩, True.intro⟩, True.intro⟩, step319725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226714 : Forces 13 101 12 [1,0,6,4,0,8,7,9,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148780 : Forces 13 101 11 [1,0,6,4,0,8,7,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step226710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226711⟩, True.intro⟩, True.intro⟩, step226712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226713⟩, step226714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87022 : Forces 13 101 10 [1,0,6,4,0,8,7,9,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148780
  decide +kernel

theorem step87023 : Forces 13 101 10 [1,0,6,4,0,8,7,0,9,0,3,2] [] Required := by
  refine priced 50 [(2,p 0x1931492a4a0e25061e314818a3122082),(3,p 0x193149264a0e25061e314818a3122082),(2,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830d14a4122082),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step87024 : Forces 13 101 10 [1,0,6,4,0,8,7,0,0,9,3,2] [] Required := by
  refine priced 10002 [(556,p 0xcaa4a0e21061e314818a3122082),(277,p 0xcaa4a0e21061e314814a3122082),(556,p 0xca6420e21061e314814a3122082),(278,p 0xca6420e21061a294814a3122082),(1666,p 0x4210)] ?_
  decide +kernel

theorem step42083 : Forces 13 101 9 [1,0,6,4,0,8,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87020⟩, True.intro⟩, True.intro⟩, step87021⟩, True.intro⟩, True.intro⟩, step87022⟩, step87023⟩, step87024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87025 : Forces 13 101 10 [1,0,6,4,0,0,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step87026 : Forces 13 101 10 [1,9,6,4,0,0,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step87027 : Forces 13 101 10 [1,0,6,4,9,0,7,8,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step226715 : Forces 13 101 12 [1,0,6,4,0,9,7,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step226716 : Forces 13 101 12 [1,11,6,4,0,9,7,8,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step226717 : Forces 13 101 12 [1,0,6,4,11,9,7,8,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step319727 : Forces 13 101 13 [1,0,6,4,0,9,7,8,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319728 : Forces 13 101 13 [1,12,6,4,0,9,7,8,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step319729 : Forces 13 101 13 [1,0,6,4,12,9,7,8,11,0,3,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step319730 : Forces 13 101 13 [1,0,6,4,0,9,7,8,11,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step226718 : Forces 13 101 12 [1,0,6,4,0,9,7,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step319727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319728⟩, True.intro⟩, True.intro⟩, step319729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226719 : Forces 13 101 12 [1,0,6,4,0,9,7,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148781 : Forces 13 101 11 [1,0,6,4,0,9,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step226715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226716⟩, True.intro⟩, True.intro⟩, step226717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226718⟩, step226719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87028 : Forces 13 101 10 [1,0,6,4,0,9,7,8,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148781
  decide +kernel

theorem step226720 : Forces 13 101 12 [1,0,6,4,0,0,7,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step226721 : Forces 13 101 12 [1,11,6,4,0,0,7,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step226722 : Forces 13 101 12 [1,0,6,4,11,0,7,8,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step319731 : Forces 13 101 13 [1,0,6,4,0,11,7,8,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319732 : Forces 13 101 13 [1,12,6,4,0,11,7,8,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step319733 : Forces 13 101 13 [1,0,6,4,12,11,7,8,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step319734 : Forces 13 101 13 [1,0,6,4,0,11,7,8,9,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226723 : Forces 13 101 12 [1,0,6,4,0,11,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step319731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319732⟩, True.intro⟩, True.intro⟩, step319733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226724 : Forces 13 101 12 [1,0,6,4,0,0,7,8,9,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step148782 : Forces 13 101 11 [1,0,6,4,0,0,7,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step226720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226721⟩, True.intro⟩, True.intro⟩, step226722⟩, step226723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87029 : Forces 13 101 10 [1,0,6,4,0,0,7,8,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148782
  decide +kernel

theorem step226725 : Forces 13 101 12 [1,0,6,4,0,0,7,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a2394814a3162882),(1,p 0x6494a04a4e44f18a4122082),(1,p 0x264a503cd14a40e1882)] ?_
  decide +kernel

theorem step226726 : Forces 13 101 12 [1,11,6,4,0,0,7,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step226727 : Forces 13 101 12 [1,0,6,4,11,0,7,8,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step388292 : Forces 13 101 14 [1,0,6,4,0,11,7,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step388293 : Forces 13 101 14 [1,13,6,4,0,11,7,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step388294 : Forces 13 101 14 [1,0,6,4,13,11,7,8,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step388295 : Forces 13 101 14 [1,0,6,4,0,11,7,8,13,9,3,2] [] Required := by
  refine priced 10002 [(198,p 0x22414820a31a3082),(39,p 0x1e39481ca3162882),(237,p 0x1e314818a3162882),(40,p 0x1e314818a3122082),(277,p 0x1e314814a3122082),(39,p 0x1a314814a3122082),(296,p 0x1a294814a3122082),(317,p 0xd14a4122082)] ?_
  decide +kernel

theorem step319735 : Forces 13 101 13 [1,0,6,4,0,11,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step388292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step388293⟩, True.intro⟩, True.intro⟩, step388294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226728 : Forces 13 101 12 [1,0,6,4,0,11,7,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319735
  decide +kernel

theorem step226729 : Forces 13 101 12 [1,0,6,4,0,0,7,8,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step148783 : Forces 13 101 11 [1,0,6,4,0,0,7,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step226725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226726⟩, True.intro⟩, True.intro⟩, step226727⟩, step226728⟩, True.intro⟩, True.intro⟩, step226729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87030 : Forces 13 101 10 [1,0,6,4,0,0,7,8,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step148783
  decide +kernel

theorem step42084 : Forces 13 101 9 [1,0,6,4,0,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step87025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87026⟩, True.intro⟩, True.intro⟩, step87027⟩, step87028⟩, True.intro⟩, True.intro⟩, step87029⟩, step87030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42085 : Forces 13 101 9 [1,0,6,4,0,0,7,0,8,0,3,2] [] Required := by
  refine priced 10001 [(313,p 0x32629264a41c9a239481ca3162882),(624,p 0x3262924c941c89a314814a3122082),(625,p 0x325a924c941c89a314814a3122082),(313,p 0x8420318c)] ?_
  decide +kernel

theorem step42086 : Forces 13 101 9 [1,0,6,4,0,0,7,0,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0x1954941c89e314814a3122082),(1,p 0x9a2420e3cb14a40a1082)] ?_
  decide +kernel

theorem step19078 : Forces 13 101 8 [1,0,6,4,0,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42081⟩, True.intro⟩, True.intro⟩, step42082⟩, step42083⟩, True.intro⟩, step42084⟩, step42085⟩, step42086⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42087 : Forces 13 101 9 [1,0,6,4,0,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step42088 : Forces 13 101 9 [1,8,6,4,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step42089 : Forces 13 101 9 [1,0,6,4,8,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(64,p 0x32c9894174c8314418820c3162882),(385,p 0x32c989417448314398818c3162882),(64,p 0x32c989415448314398818c3162882),(705,p 0x32c929413447314318818c3162882),(64,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step87031 : Forces 13 101 10 [1,0,6,4,0,8,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step87032 : Forces 13 101 10 [1,9,6,4,0,8,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step87033 : Forces 13 101 10 [1,0,6,4,9,8,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step226730 : Forces 13 101 12 [1,0,6,4,0,8,9,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step226731 : Forces 13 101 12 [1,11,6,4,0,8,9,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step226732 : Forces 13 101 12 [1,0,6,4,11,8,9,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step319736 : Forces 13 101 13 [1,0,6,4,0,8,9,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319737 : Forces 13 101 13 [1,12,6,4,0,8,9,7,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319738 : Forces 13 101 13 [1,0,6,4,12,8,9,7,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step319739 : Forces 13 101 13 [1,0,6,4,0,8,9,7,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226733 : Forces 13 101 12 [1,0,6,4,0,8,9,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step319736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319737⟩, True.intro⟩, True.intro⟩, step319738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226734 : Forces 13 101 12 [1,0,6,4,0,8,9,7,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148784 : Forces 13 101 11 [1,0,6,4,0,8,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226731⟩, True.intro⟩, True.intro⟩, step226732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226733⟩, step226734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87034 : Forces 13 101 10 [1,0,6,4,0,8,9,7,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148784
  decide +kernel

theorem step87035 : Forces 13 101 10 [1,0,6,4,0,8,0,7,9,0,3,2] [] Required := by
  refine priced 9999 [(385,p 0x19314918a41324e61e394818a3162882),(192,p 0x19314918a41324e61e314818a3122082),(961,p 0xc96a49320e61a314814a3122082),(770,p 0x39ce)] ?_
  decide +kernel

theorem step87036 : Forces 13 101 10 [1,0,6,4,0,8,0,7,0,9,3,2] [] Required := by
  refine priced 10002 [(417,p 0xc96941320e61e314818a3122082),(416,p 0xc94941120e61e314818a3122082),(834,p 0xc92941120e61a314814a3122082),(2083,p 0x39ce)] ?_
  decide +kernel

theorem step42090 : Forces 13 101 9 [1,0,6,4,0,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87032⟩, True.intro⟩, True.intro⟩, step87033⟩, True.intro⟩, step87034⟩, True.intro⟩, step87035⟩, step87036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87037 : Forces 13 101 10 [1,0,6,4,0,0,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step87038 : Forces 13 101 10 [1,9,6,4,0,0,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step87039 : Forces 13 101 10 [1,0,6,4,9,0,8,7,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step226735 : Forces 13 101 12 [1,0,6,4,0,9,8,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step226736 : Forces 13 101 12 [1,11,6,4,0,9,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step226737 : Forces 13 101 12 [1,0,6,4,11,9,8,7,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step319740 : Forces 13 101 13 [1,0,6,4,0,9,8,7,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319741 : Forces 13 101 13 [1,12,6,4,0,9,8,7,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step319742 : Forces 13 101 13 [1,0,6,4,12,9,8,7,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step319743 : Forces 13 101 13 [1,0,6,4,0,9,8,7,11,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226738 : Forces 13 101 12 [1,0,6,4,0,9,8,7,11,0,3,2] [] Required := by
  refine splitGap ?_ step319740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319741⟩, True.intro⟩, True.intro⟩, step319742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319744 : Forces 13 101 13 [1,0,6,4,0,9,8,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step319745 : Forces 13 101 13 [1,12,6,4,0,9,8,7,0,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x1525281a2948)] ?_
  decide +kernel

theorem step319746 : Forces 13 101 13 [1,0,6,4,12,9,8,7,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step319747 : Forces 13 101 13 [1,0,6,4,0,9,8,7,12,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1e314814a3122082)] ?_
  decide +kernel

theorem step226739 : Forces 13 101 12 [1,0,6,4,0,9,8,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step319744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319745⟩, True.intro⟩, True.intro⟩, step319746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148785 : Forces 13 101 11 [1,0,6,4,0,9,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step226735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226736⟩, True.intro⟩, True.intro⟩, step226737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226738⟩, step226739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87040 : Forces 13 101 10 [1,0,6,4,0,9,8,7,0,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148785
  decide +kernel

theorem step226740 : Forces 13 101 12 [1,0,6,4,0,0,8,7,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step226741 : Forces 13 101 12 [1,11,6,4,0,0,8,7,9,0,3,2] [] Required := by
  refine priced 10000 [(1429,p 0xc94a4913452902946),(1428,p 0x18a50f2c52902946)] ?_
  decide +kernel

theorem step226742 : Forces 13 101 12 [1,0,6,4,11,0,8,7,9,0,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step319748 : Forces 13 101 13 [1,0,6,4,0,11,8,7,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step319749 : Forces 13 101 13 [1,12,6,4,0,11,8,7,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step319750 : Forces 13 101 13 [1,0,6,4,12,11,8,7,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step319751 : Forces 13 101 13 [1,0,6,4,0,11,8,7,9,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step226743 : Forces 13 101 12 [1,0,6,4,0,11,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step319748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319749⟩, True.intro⟩, True.intro⟩, step319750⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226744 : Forces 13 101 12 [1,0,6,4,0,0,8,7,9,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148786 : Forces 13 101 11 [1,0,6,4,0,0,8,7,9,0,3,2] [] Required := by
  refine splitGap ?_ step226740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226741⟩, True.intro⟩, True.intro⟩, step226742⟩, step226743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87041 : Forces 13 101 10 [1,0,6,4,0,0,8,7,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step148786
  decide +kernel

theorem step226745 : Forces 13 101 12 [1,0,6,4,0,0,8,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a2394814a3162882),(1,p 0x6494a04a4e44f18a4122082),(1,p 0x264a503cd14a40e1882)] ?_
  decide +kernel

theorem step226746 : Forces 13 101 12 [1,11,6,4,0,0,8,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step226747 : Forces 13 101 12 [1,0,6,4,11,0,8,7,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step388296 : Forces 13 101 14 [1,0,6,4,0,11,8,7,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step388297 : Forces 13 101 14 [1,13,6,4,0,11,8,7,0,9,3,2] [] Required := by
  refine collision 0 2 9 12 14 ?_
  decide +kernel

theorem step388298 : Forces 13 101 14 [1,0,6,4,13,11,8,7,0,9,3,2] [] Required := by
  refine priced 10002 [(714,p 0x3262502527162882),(715,p 0x192528122082)] ?_
  decide +kernel

theorem step388299 : Forces 13 101 14 [1,0,6,4,0,11,8,7,13,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step319752 : Forces 13 101 13 [1,0,6,4,0,11,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step388296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step388297⟩, True.intro⟩, True.intro⟩, step388298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226748 : Forces 13 101 12 [1,0,6,4,0,11,8,7,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step319752
  decide +kernel

theorem step226749 : Forces 13 101 12 [1,0,6,4,0,0,8,7,11,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x9a2394814a3162882),(1,p 0x44f18a4122082),(1,p 0x3cd14a40e1882)] ?_
  decide +kernel

theorem step148787 : Forces 13 101 11 [1,0,6,4,0,0,8,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step226745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226746⟩, True.intro⟩, True.intro⟩, step226747⟩, step226748⟩, True.intro⟩, True.intro⟩, step226749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87042 : Forces 13 101 10 [1,0,6,4,0,0,8,7,0,9,3,2] [] Required := by
  refine advance 2 4 ?_ step148787
  decide +kernel

theorem step42091 : Forces 13 101 9 [1,0,6,4,0,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step87037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87038⟩, True.intro⟩, True.intro⟩, step87039⟩, step87040⟩, True.intro⟩, True.intro⟩, step87041⟩, step87042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42092 : Forces 13 101 9 [1,0,6,4,0,0,0,7,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x32629231482699e394818a3162882),(1,p 0x1931492689a314814a3122082),(1,p 0x192d492689a314814a3122082),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step42093 : Forces 13 101 9 [1,0,6,4,0,0,0,7,0,8,3,2] [] Required := by
  refine priced 10000 [(263,p 0x193128329a241481ca3162882),(1316,p 0x1925282289a314814a3122082),(263,p 0x1e318c)] ?_
  decide +kernel

theorem step19079 : Forces 13 101 8 [1,0,6,4,0,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step42087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42088⟩, True.intro⟩, True.intro⟩, step42089⟩, step42090⟩, step42091⟩, True.intro⟩, step42092⟩, step42093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19080 : Forces 13 101 8 [1,0,6,4,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(192,p 0x64c524ca69a239481ca3162882),(193,p 0x64c524ca69a2394818a3162882),(961,p 0x64c5249a689a314814a3122082),(192,p 0x64a5249a689a294814a3122082),(385,p 0x89e318c)] ?_
  decide +kernel

theorem step19081 : Forces 13 101 8 [1,0,6,4,0,0,0,0,0,7,3,2] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step8761 : Forces 13 101 7 [1,0,6,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step19074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19075⟩, True.intro⟩, True.intro⟩, step19076⟩, step19077⟩, step19078⟩, step19079⟩, step19080⟩, step19081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19082 : Forces 13 101 8 [1,0,0,4,6,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca699062873105962882),(1,p 0xcb29a688e62863104922082),(1,p 0x6534d13c631438e1882)] ?_
  decide +kernel

end Pure13L101
