import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42621 : Forces 13 101 9 [1,0,7,0,6,4,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step230078 : Forces 13 101 12 [1,8,7,0,6,4,0,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step230079 : Forces 13 101 12 [1,8,7,11,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step230080 : Forces 13 101 12 [1,8,7,0,6,4,11,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step324036 : Forces 13 101 13 [1,8,7,0,6,4,0,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step324037 : Forces 13 101 13 [1,8,7,12,6,4,0,11,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step324038 : Forces 13 101 13 [1,8,7,0,6,4,12,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step390983 : Forces 13 101 14 [1,8,7,0,6,4,0,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390984 : Forces 13 101 14 [1,8,7,13,6,4,0,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step390985 : Forces 13 101 14 [1,8,7,0,6,4,13,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390986 : Forces 13 101 14 [1,8,7,0,6,4,0,11,12,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step324039 : Forces 13 101 13 [1,8,7,0,6,4,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step390983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390984⟩, True.intro⟩, True.intro⟩, step390985⟩, True.intro⟩, True.intro⟩, step390986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324040 : Forces 13 101 13 [1,8,7,0,6,4,0,11,0,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230081 : Forces 13 101 12 [1,8,7,0,6,4,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step324036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324037⟩, True.intro⟩, True.intro⟩, step324038⟩, True.intro⟩, step324039⟩, step324040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324041 : Forces 13 101 13 [1,8,7,0,6,4,0,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step324042 : Forces 13 101 13 [1,8,7,12,6,4,0,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step324043 : Forces 13 101 13 [1,8,7,0,6,4,12,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step390987 : Forces 13 101 14 [1,8,7,0,6,4,0,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390988 : Forces 13 101 14 [1,8,7,13,6,4,0,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step390989 : Forces 13 101 14 [1,8,7,0,6,4,13,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step390990 : Forces 13 101 14 [1,8,7,0,6,4,0,12,11,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step324044 : Forces 13 101 13 [1,8,7,0,6,4,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step390987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390988⟩, True.intro⟩, True.intro⟩, step390989⟩, True.intro⟩, True.intro⟩, step390990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324045 : Forces 13 101 13 [1,8,7,0,6,4,0,0,11,12,3,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step230082 : Forces 13 101 12 [1,8,7,0,6,4,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step324041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step324042⟩, True.intro⟩, True.intro⟩, step324043⟩, step324044⟩, True.intro⟩, step324045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230083 : Forces 13 101 12 [1,8,7,0,6,4,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step150717 : Forces 13 101 11 [1,8,7,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step230078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step230079⟩, True.intro⟩, True.intro⟩, step230080⟩, step230081⟩, step230082⟩, step230083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88319 : Forces 13 101 10 [1,8,7,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150717
  decide +kernel

theorem step42622 : Forces 13 101 9 [1,8,7,0,6,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88319
  decide +kernel

theorem step42623 : Forces 13 101 9 [1,0,7,8,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step88320 : Forces 13 101 10 [1,0,7,0,6,4,8,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88321 : Forces 13 101 10 [1,9,7,0,6,4,8,0,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88322 : Forces 13 101 10 [1,0,7,9,6,4,8,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88323 : Forces 13 101 10 [1,0,7,0,6,4,8,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step230084 : Forces 13 101 12 [1,0,7,0,6,4,8,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230085 : Forces 13 101 12 [1,11,7,0,6,4,8,0,9,0,3,2] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step230086 : Forces 13 101 12 [1,0,7,11,6,4,8,0,9,0,3,2] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step230087 : Forces 13 101 12 [1,0,7,0,6,4,8,11,9,0,3,2] [] Required := by
  refine priced 10002 [(476,p 0x19314918a40f1883162882),(953,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step230088 : Forces 13 101 12 [1,0,7,0,6,4,8,0,9,11,3,2] [] Required := by
  refine priced 10000 [(144,p 0x32620e310616829320831e3882),(625,p 0x13210710830f18830e1882),(1443,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step150718 : Forces 13 101 11 [1,0,7,0,6,4,8,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step230084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230085⟩, True.intro⟩, step230086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230087⟩, True.intro⟩, step230088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88324 : Forces 13 101 10 [1,0,7,0,6,4,8,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150718
  decide +kernel

theorem step88325 : Forces 13 101 10 [1,0,7,0,6,4,8,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42624 : Forces 13 101 9 [1,0,7,0,6,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88321⟩, True.intro⟩, step88322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88323⟩, step88324⟩, step88325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88326 : Forces 13 101 10 [1,0,7,0,6,4,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step88327 : Forces 13 101 10 [1,9,7,0,6,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88328 : Forces 13 101 10 [1,0,7,9,6,4,0,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step88329 : Forces 13 101 10 [1,0,7,0,6,4,9,8,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step230089 : Forces 13 101 12 [1,0,7,0,6,4,0,8,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step390991 : Forces 13 101 14 [1,11,7,0,6,4,0,8,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390992 : Forces 13 101 14 [1,11,7,13,6,4,0,8,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step390993 : Forces 13 101 14 [1,11,7,0,6,4,13,8,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step390994 : Forces 13 101 14 [1,11,7,0,6,4,0,8,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324046 : Forces 13 101 13 [1,11,7,0,6,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step390991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390992⟩, True.intro⟩, True.intro⟩, step390993⟩, True.intro⟩, True.intro⟩, step390994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230090 : Forces 13 101 12 [1,11,7,0,6,4,0,8,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step324046
  decide +kernel

theorem step230091 : Forces 13 101 12 [1,0,7,11,6,4,0,8,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step230092 : Forces 13 101 12 [1,0,7,0,6,4,11,8,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step230093 : Forces 13 101 12 [1,0,7,0,6,4,0,8,9,11,3,2] [] Required := by
  refine priced 9998 [(345,p 0x1324e610728d1883122082),(689,p 0x1320e610728d1883122082),(345,p 0x1320e610728d14830e1882)] ?_
  decide +kernel

theorem step150719 : Forces 13 101 11 [1,0,7,0,6,4,0,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step230089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230090⟩, True.intro⟩, step230091⟩, True.intro⟩, True.intro⟩, step230092⟩, True.intro⟩, True.intro⟩, step230093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88330 : Forces 13 101 10 [1,0,7,0,6,4,0,8,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150719
  decide +kernel

theorem step230094 : Forces 13 101 12 [1,0,7,0,6,4,0,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step230095 : Forces 13 101 12 [1,11,7,0,6,4,0,8,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step230096 : Forces 13 101 12 [1,0,7,11,6,4,0,8,0,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step230097 : Forces 13 101 12 [1,0,7,0,6,4,11,8,0,9,3,2] [] Required := by
  refine priced 40 [(4,p 0xc94940d14830e1882),(1,p 0xa92940d14830e1882),(4,p 0xa92940b10830e1882),(1,p 0x12948b10830e1882)] ?_
  decide +kernel

theorem step230098 : Forces 13 101 12 [1,0,7,0,6,4,0,8,11,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step150720 : Forces 13 101 11 [1,0,7,0,6,4,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step230094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230095⟩, True.intro⟩, step230096⟩, True.intro⟩, True.intro⟩, step230097⟩, True.intro⟩, step230098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88331 : Forces 13 101 10 [1,0,7,0,6,4,0,8,0,9,3,2] [] Required := by
  refine advance 4 6 ?_ step150720
  decide +kernel

theorem step42625 : Forces 13 101 9 [1,0,7,0,6,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88327⟩, True.intro⟩, step88328⟩, True.intro⟩, True.intro⟩, step88329⟩, True.intro⟩, step88330⟩, step88331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88332 : Forces 13 101 10 [1,0,7,0,6,4,0,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step88333 : Forces 13 101 10 [1,9,7,0,6,4,0,0,8,0,3,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step88334 : Forces 13 101 10 [1,0,7,9,6,4,0,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step230099 : Forces 13 101 12 [1,0,7,0,6,4,9,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step230100 : Forces 13 101 12 [1,11,7,0,6,4,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step230101 : Forces 13 101 12 [1,0,7,11,6,4,9,0,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step230102 : Forces 13 101 12 [1,0,7,0,6,4,9,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step230103 : Forces 13 101 12 [1,0,7,0,6,4,9,0,8,11,3,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step150721 : Forces 13 101 11 [1,0,7,0,6,4,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step230099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230100⟩, True.intro⟩, step230101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step230102⟩, True.intro⟩, step230103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88335 : Forces 13 101 10 [1,0,7,0,6,4,9,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150721
  decide +kernel

theorem step230104 : Forces 13 101 12 [1,0,7,0,6,4,0,9,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step390995 : Forces 13 101 14 [1,11,7,0,6,4,0,9,8,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step390996 : Forces 13 101 14 [1,11,7,13,6,4,0,9,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step390997 : Forces 13 101 14 [1,11,7,0,6,4,13,9,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step390998 : Forces 13 101 14 [1,11,7,0,6,4,0,9,8,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step324047 : Forces 13 101 13 [1,11,7,0,6,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step390995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step390996⟩, True.intro⟩, True.intro⟩, step390997⟩, True.intro⟩, True.intro⟩, step390998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step230105 : Forces 13 101 12 [1,11,7,0,6,4,0,9,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step324047
  decide +kernel

theorem step230106 : Forces 13 101 12 [1,0,7,11,6,4,0,9,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step230107 : Forces 13 101 12 [1,0,7,0,6,4,11,9,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a40f1883122082)] ?_
  decide +kernel

theorem step230108 : Forces 13 101 12 [1,0,7,0,6,4,0,9,8,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1120e60e728d18830e1882),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step150722 : Forces 13 101 11 [1,0,7,0,6,4,0,9,8,0,3,2] [] Required := by
  refine splitGap ?_ step230104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step230105⟩, True.intro⟩, step230106⟩, True.intro⟩, True.intro⟩, step230107⟩, True.intro⟩, True.intro⟩, step230108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88336 : Forces 13 101 10 [1,0,7,0,6,4,0,9,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150722
  decide +kernel

theorem step88337 : Forces 13 101 10 [1,0,7,0,6,4,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(179,p 0x65524e610728d18830e1882),(1428,p 0x4d11ce60e728d14830e1882),(893,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step42626 : Forces 13 101 9 [1,0,7,0,6,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88333⟩, True.intro⟩, step88334⟩, True.intro⟩, True.intro⟩, step88335⟩, step88336⟩, True.intro⟩, step88337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42627 : Forces 13 101 9 [1,0,7,0,6,4,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x194d120e60e728d14830e1882),(1666,p 0x9a239ce10840a1082)] ?_
  decide +kernel

theorem step19206 : Forces 13 101 8 [1,0,7,0,6,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42622⟩, True.intro⟩, step42623⟩, True.intro⟩, True.intro⟩, step42624⟩, step42625⟩, step42626⟩, step42627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19207 : Forces 13 101 8 [1,0,0,7,6,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x65965324e612728839069a3082),(416,p 0x65965324e61072873906962882),(834,p 0x194d13c739838a1082),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step42628 : Forces 13 101 9 [1,0,0,0,6,4,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step42629 : Forces 13 101 9 [1,8,0,0,6,4,7,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x55321081218c6)] ?_
  decide +kernel

theorem step88338 : Forces 13 101 10 [1,0,8,0,6,4,7,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step88339 : Forces 13 101 10 [1,9,8,0,6,4,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step88340 : Forces 13 101 10 [1,0,8,9,6,4,7,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 7 17 ?_
  decide +kernel

theorem step88341 : Forces 13 101 10 [1,0,8,0,6,4,7,9,0,0,3,2] [] Required := by
  refine priced 10005 [(417,p 0x1964c4a0624e312612929120831a3082),(1041,p 0x32992940b10830e1882),(209,p 0xca64a5010840e1882),(416,p 0x25290a1082)] ?_
  decide +kernel

theorem step324048 : Forces 13 101 13 [1,0,8,0,6,4,7,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step426432 : Forces 13 101 15 [1,12,8,0,6,4,7,0,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step426433 : Forces 13 101 15 [1,12,8,14,6,4,7,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step426434 : Forces 13 101 15 [1,12,8,0,6,4,7,14,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step426435 : Forces 13 101 15 [1,12,8,0,6,4,7,0,9,14,3,2] [] Required := by
  refine collision 4 7 9 11 17 ?_
  decide +kernel

theorem step390999 : Forces 13 101 14 [1,12,8,0,6,4,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step426432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step426433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step426434⟩, True.intro⟩, step426435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step324049 : Forces 13 101 13 [1,12,8,0,6,4,7,0,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step390999
  decide +kernel

theorem step324050 : Forces 13 101 13 [1,0,8,12,6,4,7,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step324051 : Forces 13 101 13 [1,0,8,0,6,4,7,12,9,0,3,2] [] Required := by
  refine priced 10001 [(465,p 0xc98a48c520628e314618a29320831e3882),(233,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step324052 : Forces 13 101 13 [1,0,8,0,6,4,7,0,9,12,3,2] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step230109 : Forces 13 101 12 [1,0,8,0,6,4,7,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step324048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step324049⟩, True.intro⟩, step324050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step324051⟩, True.intro⟩, step324052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150723 : Forces 13 101 11 [1,0,8,0,6,4,7,0,9,0,3,2] [] Required := by
  refine advance 5 7 ?_ step230109
  decide +kernel

theorem step88342 : Forces 13 101 10 [1,0,8,0,6,4,7,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step150723
  decide +kernel

theorem step88343 : Forces 13 101 10 [1,0,8,0,6,4,7,0,0,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(834,p 0x5d3210710830b14830e1882),(833,p 0x553210710830b10830e1882)] ?_
  decide +kernel

theorem step42630 : Forces 13 101 9 [1,0,8,0,6,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88339⟩, True.intro⟩, step88340⟩, True.intro⟩, True.intro⟩, True.intro⟩, step88341⟩, step88342⟩, step88343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42631 : Forces 13 101 9 [1,0,0,8,6,4,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step42632 : Forces 13 101 9 [1,0,0,0,6,4,7,8,0,0,3,2] [] Required := by
  refine priced 10000 [(327,p 0x32c98940c49c624c31252689e3882),(73,p 0x32c94940949c4a4c25252689e3882),(1200,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step42633 : Forces 13 101 9 [1,0,0,0,6,4,7,0,8,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c21051e58e1882),(834,p 0x193149264a0e21061e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step42634 : Forces 13 101 9 [1,0,0,0,6,4,7,0,0,8,3,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step19208 : Forces 13 101 8 [1,0,0,0,6,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42629⟩, step42630⟩, step42631⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42632⟩, step42633⟩, step42634⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
