import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13637 : Forces 13 101 8 [1,0,3,0,0,0,0,5,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step13638 : Forces 13 101 8 [1,7,3,0,0,0,0,5,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x1725291e6962108),(1,p 0x25291e6962108)] ?_
  decide +kernel

theorem step13639 : Forces 13 101 8 [1,0,3,7,0,0,0,5,0,0,2,4] [] Required := by
  refine priced 10002 [(206,p 0x659312832ba2414820a31a3082),(88,p 0x6593128269a2394818a3162882),(177,p 0x65931282699e314818a3162882),(88,p 0x65931282689e314818a3122082),(412,p 0x65725282689a294814a3122082),(470,p 0x65525282289a294814a3122082)] ?_
  decide +kernel

theorem step29645 : Forces 13 101 9 [1,0,3,0,7,0,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step29646 : Forces 13 101 9 [1,8,3,0,7,0,0,5,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0xba64a5044d18c5122106)] ?_
  decide +kernel

theorem step29647 : Forces 13 101 9 [1,0,3,8,7,0,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step63155 : Forces 13 101 10 [1,0,3,0,7,8,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63156 : Forces 13 101 10 [1,9,3,0,7,8,0,5,0,0,2,4] [] Required := by
  refine priced 9999 [(714,p 0x1964c4a0992730839468c41852082902),(715,p 0x3299294111ce6122106),(714,p 0x2e99294111ce6122106)] ?_
  decide +kernel

theorem step63157 : Forces 13 101 10 [1,0,3,9,7,8,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63158 : Forces 13 101 10 [1,0,3,0,7,8,9,5,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63159 : Forces 13 101 10 [1,0,3,0,7,8,0,5,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63160 : Forces 13 101 10 [1,0,3,0,7,8,0,5,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step29648 : Forces 13 101 9 [1,0,3,0,7,8,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63156⟩, True.intro⟩, step63157⟩, True.intro⟩, True.intro⟩, step63158⟩, True.intro⟩, step63159⟩, step63160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63161 : Forces 13 101 10 [1,0,3,0,7,0,8,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63162 : Forces 13 101 10 [1,9,3,0,7,0,8,5,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step63163 : Forces 13 101 10 [1,0,3,9,7,0,8,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step63164 : Forces 13 101 10 [1,0,3,0,7,9,8,5,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63165 : Forces 13 101 10 [1,0,3,0,7,0,8,5,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63166 : Forces 13 101 10 [1,0,3,0,7,0,8,5,0,9,2,4] [] Required := by
  refine priced 10000 [(385,p 0xc98940b49c990628f1883162882),(192,p 0xc98940b49c990628d1883162882),(192,p 0xc98940b49c890628d1883162882),(962,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step29649 : Forces 13 101 9 [1,0,3,0,7,0,8,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63162⟩, True.intro⟩, step63163⟩, True.intro⟩, step63164⟩, True.intro⟩, True.intro⟩, step63165⟩, step63166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29650 : Forces 13 101 9 [1,0,3,0,7,0,0,5,8,0,2,4] [] Required := by
  refine priced 20 [(1,p 0x32629231482e992628d1883162882),(1,p 0x326292314826992628d1883162882)] ?_
  decide +kernel

theorem step29651 : Forces 13 101 9 [1,0,3,0,7,0,0,5,0,8,2,4] [] Required := by
  refine priced 40 [(1,p 0x1931282e990628d1883162882),(2,p 0x19312826890628d1883122082),(4,p 0x1325282278c628b10830e1882),(1,p 0x1325282278c628910830e1882)] ?_
  decide +kernel

theorem step13640 : Forces 13 101 8 [1,0,3,0,7,0,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29646⟩, True.intro⟩, step29647⟩, True.intro⟩, step29648⟩, step29649⟩, True.intro⟩, step29650⟩, step29651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29652 : Forces 13 101 9 [1,0,3,0,0,7,0,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step29653 : Forces 13 101 9 [1,8,3,0,0,7,0,5,0,0,2,4] [] Required := by
  refine priced 4 [(1,p 0xba64a504473986922106),(1,p 0x2e992940739c6922106)] ?_
  decide +kernel

theorem step29654 : Forces 13 101 9 [1,0,3,8,0,7,0,5,0,0,2,4] [] Required := by
  refine priced 50 [(1,p 0x32c98941324e622394818a3162882),(2,p 0x32c98941324e622394818a3122082),(1,p 0x32c98941324e61e314818a3122082),(2,p 0x32a92941120e61a294814a3122082),(2,p 0x194c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step63167 : Forces 13 101 10 [1,0,3,0,8,7,0,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step63168 : Forces 13 101 10 [1,9,3,0,8,7,0,5,0,0,2,4] [] Required := by
  refine priced 9999 [(714,p 0x1964c4a0992730839468c41852082902),(715,p 0x3299294111ce6122106),(714,p 0x2e99294111ce6122106)] ?_
  decide +kernel

theorem step63169 : Forces 13 101 10 [1,0,3,9,8,7,0,5,0,0,2,4] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step63170 : Forces 13 101 10 [1,0,3,0,8,7,9,5,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63171 : Forces 13 101 10 [1,0,3,0,8,7,0,5,9,0,2,4] [] Required := by
  refine priced 80 [(8,p 0x19314918a41324e612728d1883162882),(1,p 0xc94a4911ce60e1882),(1,p 0x16a5111ce60e1882),(1,p 0x5a941ce70e1882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step63172 : Forces 13 101 10 [1,0,3,0,8,7,0,5,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step29655 : Forces 13 101 9 [1,0,3,0,8,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63168⟩, True.intro⟩, step63169⟩, True.intro⟩, True.intro⟩, step63170⟩, True.intro⟩, step63171⟩, step63172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29656 : Forces 13 101 9 [1,0,3,0,0,7,8,5,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step29657 : Forces 13 101 9 [1,0,3,0,0,7,0,5,8,0,2,4] [] Required := by
  refine priced 10004 [(272,p 0x32629231482e49cc4cd1883162882),(489,p 0x32629231482649cc44d1883162882),(109,p 0x32629231482649cc34d1483122082),(760,p 0x2d4a2239cc34910830e1882),(55,p 0x2d4a2239cc2c910830e1882)] ?_
  decide +kernel

theorem step29658 : Forces 13 101 9 [1,0,3,0,0,7,0,5,0,8,2,4] [] Required := by
  refine priced 10001 [(1000,p 0x1931282641cc44d1883122082),(667,p 0x25292241cc34910830e1882),(333,p 0x94a439ce34910830e1882)] ?_
  decide +kernel

theorem step13641 : Forces 13 101 8 [1,0,3,0,0,7,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29653⟩, True.intro⟩, step29654⟩, step29655⟩, True.intro⟩, step29656⟩, True.intro⟩, step29657⟩, step29658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29659 : Forces 13 101 9 [1,0,3,0,0,0,7,5,0,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step29660 : Forces 13 101 9 [1,8,3,0,0,0,7,5,0,0,2,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step29661 : Forces 13 101 9 [1,0,3,8,0,0,7,5,0,0,2,4] [] Required := by
  refine priced 10005 [(323,p 0x32c98940c49c9a241481ca3162882),(1129,p 0x32b92940949c89e294814a3122082),(161,p 0xc92949114a50e1882)] ?_
  decide +kernel

theorem step63173 : Forces 13 101 10 [1,0,3,0,8,0,7,5,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step63174 : Forces 13 101 10 [1,9,3,0,8,0,7,5,0,0,2,4] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step63175 : Forces 13 101 10 [1,0,3,9,8,0,7,5,0,0,2,4] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step63176 : Forces 13 101 10 [1,0,3,0,8,9,7,5,0,0,2,4] [] Required := by
  refine priced 10001 [(313,p 0x1964c4a05a4e252612928f1883162882),(312,p 0x1964c4a04a4e252612928f1883162882),(625,p 0x32992940b10830e1882),(625,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step63177 : Forces 13 101 10 [1,0,3,0,8,0,7,5,9,0,2,4] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c992628f1c83162882),(1,p 0x19314918a40b51c992628f1883162882)] ?_
  decide +kernel

theorem step63178 : Forces 13 101 10 [1,0,3,0,8,0,7,5,0,9,2,4] [] Required := by
  refine priced 10000 [(385,p 0xc98940b49c990628f1883162882),(192,p 0xc98940b49c990628d1883162882),(192,p 0xc98940b49c890628d1883162882),(962,p 0x94a478c628910830e1882)] ?_
  decide +kernel

theorem step29662 : Forces 13 101 9 [1,0,3,0,8,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step63173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step63174⟩, True.intro⟩, step63175⟩, True.intro⟩, step63176⟩, True.intro⟩, True.intro⟩, step63177⟩, step63178⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29663 : Forces 13 101 9 [1,0,3,0,0,8,7,5,0,0,2,4] [] Required := by
  refine priced 9996 [(31,p 0x32c98940c49c624c4d120831e3882),(368,p 0x32c98940c49c624c4d120831a3082),(30,p 0x32c98940b49c4a4c4d120831a3082),(1227,p 0xca64a5034910830e1882),(184,p 0x264a502c910830e1882)] ?_
  decide +kernel

theorem step29664 : Forces 13 101 9 [1,0,3,0,0,0,7,5,8,0,2,4] [] Required := by
  refine priced 10000 [(833,p 0x326292314818a3934cd1883162882),(834,p 0xf2c910830e1882)] ?_
  decide +kernel

theorem step29665 : Forces 13 101 9 [1,0,3,0,0,0,7,5,0,8,2,4] [] Required := by
  refine priced 9998 [(526,p 0x19312818939344f1c83162882),(263,p 0x192d2812939144b1483122082),(790,p 0x12948f34910830e1882),(263,p 0x12948d2c910830e1882)] ?_
  decide +kernel

theorem step13642 : Forces 13 101 8 [1,0,3,0,0,0,7,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step29659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step29660⟩, True.intro⟩, step29661⟩, step29662⟩, step29663⟩, True.intro⟩, True.intro⟩, step29664⟩, step29665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13643 : Forces 13 101 8 [1,0,3,0,0,0,0,5,7,0,2,4] [] Required := by
  refine priced 10003 [(263,p 0x64c52462905d34cd1883162882),(526,p 0x64c52462904d344d1883162882),(264,p 0x64c52462904d33cb1483122082),(263,p 0x44f2c910830e1882),(263,p 0x3cd14a50e1882)] ?_
  decide +kernel

theorem step13644 : Forces 13 101 8 [1,0,3,0,0,0,0,5,0,7,2,4] [] Required := by
  refine priced 10 [(1,p 0x3262504d144d1483122082),(1,p 0x4a5244f34b10830e1882)] ?_
  decide +kernel

theorem step6453 : Forces 13 101 7 [1,0,3,0,0,0,0,5,0,0,2,4] [] Required := by
  refine splitGap ?_ step13637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step13638⟩, True.intro⟩, step13639⟩, step13640⟩, step13641⟩, step13642⟩, True.intro⟩, step13643⟩, step13644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2528 : Forces 13 101 6 [1,0,3,0,0,0,0,5,0,0,2,4] [] Required := by
  refine advance 10 12 ?_ step6453
  decide +kernel

end Pure13L101
