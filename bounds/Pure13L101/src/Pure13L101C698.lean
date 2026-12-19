import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30955 : Forces 13 101 9 [1,0,7,0,6,4,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step192007 : Forces 13 101 12 [1,8,7,0,6,4,0,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step192008 : Forces 13 101 12 [1,8,7,11,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step192009 : Forces 13 101 12 [1,8,7,0,6,4,11,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step280065 : Forces 13 101 13 [1,8,7,0,6,4,0,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280066 : Forces 13 101 13 [1,8,7,12,6,4,0,11,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280067 : Forces 13 101 13 [1,8,7,0,6,4,12,11,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step363730 : Forces 13 101 14 [1,8,7,0,6,4,0,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363731 : Forces 13 101 14 [1,8,7,13,6,4,0,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step363732 : Forces 13 101 14 [1,8,7,0,6,4,13,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363733 : Forces 13 101 14 [1,8,7,0,6,4,0,11,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step280068 : Forces 13 101 13 [1,8,7,0,6,4,0,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step363730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363731⟩, True.intro⟩, True.intro⟩, step363732⟩, True.intro⟩, True.intro⟩, step363733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280069 : Forces 13 101 13 [1,8,7,0,6,4,0,11,0,12,2,3] [] Required := by
  refine priced 11 [(1,p 0x6494a0890730739468c41842082102),(3,p 0x4a523c73982108)] ?_
  decide +kernel

theorem step192010 : Forces 13 101 12 [1,8,7,0,6,4,0,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step280065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280066⟩, True.intro⟩, True.intro⟩, step280067⟩, True.intro⟩, step280068⟩, step280069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280070 : Forces 13 101 13 [1,8,7,0,6,4,0,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step280071 : Forces 13 101 13 [1,8,7,12,6,4,0,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step280072 : Forces 13 101 13 [1,8,7,0,6,4,12,0,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step363734 : Forces 13 101 14 [1,8,7,0,6,4,0,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363735 : Forces 13 101 14 [1,8,7,13,6,4,0,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step363736 : Forces 13 101 14 [1,8,7,0,6,4,13,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step363737 : Forces 13 101 14 [1,8,7,0,6,4,0,12,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step280073 : Forces 13 101 13 [1,8,7,0,6,4,0,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step363734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363735⟩, True.intro⟩, True.intro⟩, step363736⟩, True.intro⟩, True.intro⟩, step363737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280074 : Forces 13 101 13 [1,8,7,0,6,4,0,0,11,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step192011 : Forces 13 101 12 [1,8,7,0,6,4,0,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step280070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280071⟩, True.intro⟩, True.intro⟩, step280072⟩, step280073⟩, True.intro⟩, step280074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192012 : Forces 13 101 12 [1,8,7,0,6,4,0,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step120591 : Forces 13 101 11 [1,8,7,0,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step192007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192008⟩, True.intro⟩, True.intro⟩, step192009⟩, step192010⟩, step192011⟩, step192012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65581 : Forces 13 101 10 [1,8,7,0,6,4,0,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120591
  decide +kernel

theorem step30956 : Forces 13 101 9 [1,8,7,0,6,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65581
  decide +kernel

theorem step30957 : Forces 13 101 9 [1,0,7,8,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step65582 : Forces 13 101 10 [1,0,7,0,6,4,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65583 : Forces 13 101 10 [1,9,7,0,6,4,8,0,0,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65584 : Forces 13 101 10 [1,0,7,9,6,4,8,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65585 : Forces 13 101 10 [1,0,7,0,6,4,8,9,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step192013 : Forces 13 101 12 [1,0,7,0,6,4,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step192014 : Forces 13 101 12 [1,11,7,0,6,4,8,0,9,0,2,3] [] Required := by
  refine collision 0 2 5 7 12 ?_
  decide +kernel

theorem step192015 : Forces 13 101 12 [1,0,7,11,6,4,8,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step192016 : Forces 13 101 12 [1,0,7,0,6,4,8,11,9,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0xc98a48c520628e314616a29320831e3882),(689,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step192017 : Forces 13 101 12 [1,0,7,0,6,4,8,0,9,11,2,3] [] Required := by
  refine priced 9998 [(161,p 0x32620e310618829320831a3082),(613,p 0x990838f18830e1882),(1484,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step120592 : Forces 13 101 11 [1,0,7,0,6,4,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step192013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192014⟩, True.intro⟩, step192015⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192016⟩, True.intro⟩, step192017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65586 : Forces 13 101 10 [1,0,7,0,6,4,8,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120592
  decide +kernel

theorem step65587 : Forces 13 101 10 [1,0,7,0,6,4,8,0,0,9,2,3] [] Required := by
  refine priced 40 [(1,p 0xcb24a0e250612828f1c831a3082),(1,p 0xca64a0e210610828d18830e1882),(5,p 0x5d3210710830d10830e1882),(3,p 0x1321080a1082)] ?_
  decide +kernel

theorem step30958 : Forces 13 101 9 [1,0,7,0,6,4,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65583⟩, True.intro⟩, step65584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65585⟩, step65586⟩, step65587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65588 : Forces 13 101 10 [1,0,7,0,6,4,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step65589 : Forces 13 101 10 [1,9,7,0,6,4,0,8,0,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65590 : Forces 13 101 10 [1,0,7,9,6,4,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65591 : Forces 13 101 10 [1,0,7,0,6,4,9,8,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65592 : Forces 13 101 10 [1,0,7,0,6,4,0,8,9,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x19314918a41324e612728f1883162882),(278,p 0x19314918a41324e612728f1883122082),(555,p 0x19314918a41324e610728d1883122082),(1389,p 0xa1082)] ?_
  decide +kernel

theorem step280075 : Forces 13 101 13 [1,0,7,0,6,4,0,8,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step435541 : Forces 13 101 16 [1,12,7,0,6,4,0,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435542 : Forces 13 101 16 [1,12,7,15,6,4,0,8,0,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca)] ?_
  decide +kernel

theorem step435543 : Forces 13 101 16 [1,12,7,0,6,4,15,8,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step435544 : Forces 13 101 16 [1,12,7,0,6,4,0,8,15,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x890730839468c41842082102)] ?_
  decide +kernel

theorem step411473 : Forces 13 101 15 [1,12,7,0,6,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435542⟩, True.intro⟩, True.intro⟩, step435543⟩, True.intro⟩, step435544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363738 : Forces 13 101 14 [1,12,7,0,6,4,0,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411473
  decide +kernel

theorem step280076 : Forces 13 101 13 [1,12,7,0,6,4,0,8,0,9,2,3] [] Required := by
  refine advance 0 2 ?_ step363738
  decide +kernel

theorem step280077 : Forces 13 101 13 [1,0,7,12,6,4,0,8,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step280078 : Forces 13 101 13 [1,0,7,0,6,4,12,8,0,9,2,3] [] Required := by
  refine priced 50 [(1,p 0x19312812938d14830e1882),(9,p 0xb92940d14830e1882),(5,p 0x25290a1082)] ?_
  decide +kernel

theorem step280079 : Forces 13 101 13 [1,0,7,0,6,4,0,8,12,9,2,3] [] Required := by
  refine priced 17 [(1,p 0x1524e610728f1883162882),(1,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step192018 : Forces 13 101 12 [1,0,7,0,6,4,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step280075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step280076⟩, True.intro⟩, step280077⟩, True.intro⟩, True.intro⟩, step280078⟩, True.intro⟩, step280079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120593 : Forces 13 101 11 [1,0,7,0,6,4,0,8,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step192018
  decide +kernel

theorem step65593 : Forces 13 101 10 [1,0,7,0,6,4,0,8,0,9,2,3] [] Required := by
  refine advance 4 6 ?_ step120593
  decide +kernel

theorem step30959 : Forces 13 101 9 [1,0,7,0,6,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65589⟩, True.intro⟩, step65590⟩, True.intro⟩, True.intro⟩, step65591⟩, True.intro⟩, step65592⟩, step65593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65594 : Forces 13 101 10 [1,0,7,0,6,4,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step65595 : Forces 13 101 10 [1,9,7,0,6,4,0,0,8,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65596 : Forces 13 101 10 [1,0,7,9,6,4,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step192019 : Forces 13 101 12 [1,0,7,0,6,4,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step192020 : Forces 13 101 12 [1,11,7,0,6,4,9,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step192021 : Forces 13 101 12 [1,0,7,11,6,4,9,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step192022 : Forces 13 101 12 [1,0,7,0,6,4,9,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step192023 : Forces 13 101 12 [1,0,7,0,6,4,9,0,8,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step120594 : Forces 13 101 11 [1,0,7,0,6,4,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step192019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192020⟩, True.intro⟩, step192021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192022⟩, True.intro⟩, step192023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65597 : Forces 13 101 10 [1,0,7,0,6,4,9,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120594
  decide +kernel

theorem step65598 : Forces 13 101 10 [1,0,7,0,6,4,0,9,8,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x19314918a41324e612728f1883162882),(278,p 0x19314918a41324e612728f1883122082),(555,p 0x19314918a41324e610728d1883122082),(1389,p 0xa1082)] ?_
  decide +kernel

theorem step65599 : Forces 13 101 10 [1,0,7,0,6,4,0,0,8,9,2,3] [] Required := by
  refine priced 9998 [(135,p 0x6592ce61272911c831a3082),(1216,p 0x4d11ce60e728d14830e1882),(946,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step30960 : Forces 13 101 9 [1,0,7,0,6,4,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65595⟩, True.intro⟩, step65596⟩, True.intro⟩, True.intro⟩, step65597⟩, step65598⟩, True.intro⟩, step65599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30961 : Forces 13 101 9 [1,0,7,0,6,4,0,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step14122 : Forces 13 101 8 [1,0,7,0,6,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30956⟩, True.intro⟩, step30957⟩, True.intro⟩, True.intro⟩, step30958⟩, step30959⟩, step30960⟩, step30961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14123 : Forces 13 101 8 [1,0,0,7,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(110,p 0x65965724e612728939079a3082),(659,p 0x65965324e610728839069a3082),(660,p 0x194d13c739838a1082),(439,p 0x174d11ce70a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step30962 : Forces 13 101 9 [1,0,0,0,6,4,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step30963 : Forces 13 101 9 [1,8,0,0,6,4,7,0,0,0,2,3] [] Required := by
  refine priced 5 [(1,p 0x195d3210710830d24318818c2),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step30964 : Forces 13 101 9 [1,0,8,0,6,4,7,0,0,0,2,3] [] Required := by
  refine priced 10001 [(303,p 0x32ca64a0e250610828f1883122082),(606,p 0x32ca64a0e210610828d14830e1882),(303,p 0x195d3210710830d10830e1882),(758,p 0x19553210710830d10830e1882),(757,p 0x25290a1082)] ?_
  decide +kernel

theorem step30965 : Forces 13 101 9 [1,0,0,8,6,4,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step30966 : Forces 13 101 9 [1,0,0,0,6,4,7,8,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30967 : Forces 13 101 9 [1,0,0,0,6,4,7,0,8,0,2,3] [] Required := by
  refine priced 9998 [(769,p 0x32629254941c4a0c21051e6922082),(769,p 0x193149264a0e21061a48e1882),(770,p 0x38a1082)] ?_
  decide +kernel

theorem step30968 : Forces 13 101 9 [1,0,0,0,6,4,7,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step14124 : Forces 13 101 8 [1,0,0,0,6,4,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30963⟩, step30964⟩, step30965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30966⟩, step30967⟩, step30968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30969 : Forces 13 101 9 [1,0,0,0,6,4,0,7,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step192024 : Forces 13 101 12 [1,8,0,0,6,4,0,7,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step280080 : Forces 13 101 13 [1,8,11,0,6,4,0,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step280081 : Forces 13 101 13 [1,8,11,12,6,4,0,7,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step280082 : Forces 13 101 13 [1,8,11,0,6,4,12,7,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step280083 : Forces 13 101 13 [1,8,11,0,6,4,0,7,12,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step363739 : Forces 13 101 14 [1,8,11,0,6,4,0,7,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step363740 : Forces 13 101 14 [1,8,11,13,6,4,0,7,0,12,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step363741 : Forces 13 101 14 [1,8,11,0,6,4,13,7,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step363742 : Forces 13 101 14 [1,8,11,0,6,4,0,7,13,12,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step280084 : Forces 13 101 13 [1,8,11,0,6,4,0,7,0,12,2,3] [] Required := by
  refine splitGap ?_ step363739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363740⟩, True.intro⟩, True.intro⟩, step363741⟩, True.intro⟩, step363742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192025 : Forces 13 101 12 [1,8,11,0,6,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step280080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280081⟩, True.intro⟩, True.intro⟩, step280082⟩, True.intro⟩, step280083⟩, step280084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280085 : Forces 13 101 13 [1,8,0,11,6,4,0,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step280086 : Forces 13 101 13 [1,8,12,11,6,4,0,7,0,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step280087 : Forces 13 101 13 [1,8,0,11,6,4,12,7,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281293894984a4a34518828c2),(1000,p 0xca64a501c318818c2),(333,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step363743 : Forces 13 101 14 [1,8,0,11,6,4,0,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step363744 : Forces 13 101 14 [1,8,13,11,6,4,0,7,12,0,2,3] [] Required := by
  refine collision 1 3 3 6 21 ?_
  decide +kernel

theorem step363745 : Forces 13 101 14 [1,8,0,11,6,4,13,7,12,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step411474 : Forces 13 101 15 [1,8,0,11,6,4,0,7,12,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step411475 : Forces 13 101 15 [1,8,14,11,6,4,0,7,12,13,2,3] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step411476 : Forces 13 101 15 [1,8,0,11,6,4,14,7,12,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step363746 : Forces 13 101 14 [1,8,0,11,6,4,0,7,12,13,2,3] [] Required := by
  refine splitGap ?_ step411474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280088 : Forces 13 101 13 [1,8,0,11,6,4,0,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step363743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363744⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363745⟩, True.intro⟩, True.intro⟩, step363746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280089 : Forces 13 101 13 [1,8,0,11,6,4,0,7,0,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step192026 : Forces 13 101 12 [1,8,0,11,6,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step280085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280087⟩, True.intro⟩, step280088⟩, step280089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280090 : Forces 13 101 13 [1,8,0,0,6,4,11,7,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step280091 : Forces 13 101 13 [1,8,12,0,6,4,11,7,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step280092 : Forces 13 101 13 [1,8,0,12,6,4,11,7,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step363747 : Forces 13 101 14 [1,8,0,0,6,4,11,7,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363748 : Forces 13 101 14 [1,8,13,0,6,4,11,7,12,0,2,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step363749 : Forces 13 101 14 [1,8,0,13,6,4,11,7,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step363750 : Forces 13 101 14 [1,8,0,0,6,4,11,7,12,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step280093 : Forces 13 101 13 [1,8,0,0,6,4,11,7,12,0,2,3] [] Required := by
  refine splitGap ?_ step363747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363748⟩, step363749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280094 : Forces 13 101 13 [1,8,0,0,6,4,11,7,0,12,2,3] [] Required := by
  refine priced 4 [(1,p 0x992940b1c318818c2),(1,p 0x25291618c6)] ?_
  decide +kernel

theorem step192027 : Forces 13 101 12 [1,8,0,0,6,4,11,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step280090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280091⟩, step280092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280093⟩, step280094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280095 : Forces 13 101 13 [1,8,0,0,6,4,0,7,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step363751 : Forces 13 101 14 [1,8,12,0,6,4,0,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step363752 : Forces 13 101 14 [1,8,12,13,6,4,0,7,11,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step363753 : Forces 13 101 14 [1,8,12,0,6,4,13,7,11,0,2,3] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step363754 : Forces 13 101 14 [1,8,12,0,6,4,0,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280096 : Forces 13 101 13 [1,8,12,0,6,4,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step363751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step363752⟩, True.intro⟩, True.intro⟩, step363753⟩, True.intro⟩, True.intro⟩, step363754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280097 : Forces 13 101 13 [1,8,0,12,6,4,0,7,11,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step363755 : Forces 13 101 14 [1,8,0,0,6,4,12,7,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step363756 : Forces 13 101 14 [1,8,13,0,6,4,12,7,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step363757 : Forces 13 101 14 [1,8,0,13,6,4,12,7,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step363758 : Forces 13 101 14 [1,8,0,0,6,4,12,7,11,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step280098 : Forces 13 101 13 [1,8,0,0,6,4,12,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step363755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363756⟩, step363757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step363758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363759 : Forces 13 101 14 [1,8,0,0,6,4,0,7,11,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step435545 : Forces 13 101 16 [1,8,13,0,6,4,0,7,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step435546 : Forces 13 101 16 [1,8,13,15,6,4,0,7,11,12,2,3] [] Required := by
  refine collision 2 4 8 12 28 ?_
  decide +kernel

theorem step435547 : Forces 13 101 16 [1,8,13,0,6,4,15,7,11,12,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step411477 : Forces 13 101 15 [1,8,13,0,6,4,0,7,11,12,2,3] [] Required := by
  refine splitGap ?_ step435545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435546⟩, True.intro⟩, True.intro⟩, step435547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363760 : Forces 13 101 14 [1,8,13,0,6,4,0,7,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step411477
  decide +kernel

theorem step363761 : Forces 13 101 14 [1,8,0,13,6,4,0,7,11,12,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step363762 : Forces 13 101 14 [1,8,0,0,6,4,13,7,11,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step280099 : Forces 13 101 13 [1,8,0,0,6,4,0,7,11,12,2,3] [] Required := by
  refine splitGap ?_ step363759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step363760⟩, step363761⟩, True.intro⟩, True.intro⟩, step363762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192028 : Forces 13 101 12 [1,8,0,0,6,4,0,7,11,0,2,3] [] Required := by
  refine splitGap ?_ step280095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280096⟩, step280097⟩, True.intro⟩, True.intro⟩, step280098⟩, True.intro⟩, True.intro⟩, step280099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280100 : Forces 13 101 13 [1,8,0,0,6,4,0,7,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step411478 : Forces 13 101 15 [1,8,12,0,6,4,0,7,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step411479 : Forces 13 101 15 [1,8,12,14,6,4,0,7,0,11,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step411480 : Forces 13 101 15 [1,8,12,0,6,4,14,7,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step411481 : Forces 13 101 15 [1,8,12,0,6,4,0,7,14,11,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step363763 : Forces 13 101 14 [1,8,12,0,6,4,0,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step411478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411479⟩, True.intro⟩, True.intro⟩, step411480⟩, True.intro⟩, step411481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280101 : Forces 13 101 13 [1,8,12,0,6,4,0,7,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363763
  decide +kernel

theorem step411482 : Forces 13 101 15 [1,8,0,12,6,4,0,7,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step411483 : Forces 13 101 15 [1,8,14,12,6,4,0,7,0,11,2,3] [] Required := by
  refine collision 1 3 3 6 22 ?_
  decide +kernel

theorem step411484 : Forces 13 101 15 [1,8,0,12,6,4,14,7,0,11,2,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step435548 : Forces 13 101 16 [1,8,0,12,6,4,0,7,14,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435549 : Forces 13 101 16 [1,8,15,12,6,4,0,7,14,11,2,3] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step435550 : Forces 13 101 16 [1,8,0,12,6,4,15,7,14,11,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step411485 : Forces 13 101 15 [1,8,0,12,6,4,0,7,14,11,2,3] [] Required := by
  refine splitGap ?_ step435548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363764 : Forces 13 101 14 [1,8,0,12,6,4,0,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step411482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411484⟩, True.intro⟩, step411485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280102 : Forces 13 101 13 [1,8,0,12,6,4,0,7,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363764
  decide +kernel

theorem step280103 : Forces 13 101 13 [1,8,0,0,6,4,12,7,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step411486 : Forces 13 101 15 [1,8,0,0,6,4,0,7,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step411487 : Forces 13 101 15 [1,8,14,0,6,4,0,7,12,11,2,3] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step435551 : Forces 13 101 16 [1,8,0,14,6,4,0,7,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step435552 : Forces 13 101 16 [1,8,15,14,6,4,0,7,12,11,2,3] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step435553 : Forces 13 101 16 [1,8,0,14,6,4,15,7,12,11,2,3] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step411488 : Forces 13 101 15 [1,8,0,14,6,4,0,7,12,11,2,3] [] Required := by
  refine splitGap ?_ step435551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411489 : Forces 13 101 15 [1,8,0,0,6,4,14,7,12,11,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step363765 : Forces 13 101 14 [1,8,0,0,6,4,0,7,12,11,2,3] [] Required := by
  refine splitGap ?_ step411486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411487⟩, step411488⟩, True.intro⟩, True.intro⟩, step411489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280104 : Forces 13 101 13 [1,8,0,0,6,4,0,7,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step363765
  decide +kernel

theorem step192029 : Forces 13 101 12 [1,8,0,0,6,4,0,7,0,11,2,3] [] Required := by
  refine splitGap ?_ step280100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280101⟩, step280102⟩, True.intro⟩, True.intro⟩, step280103⟩, True.intro⟩, step280104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120595 : Forces 13 101 11 [1,8,0,0,6,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step192024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192025⟩, step192026⟩, True.intro⟩, True.intro⟩, step192027⟩, True.intro⟩, step192028⟩, step192029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65600 : Forces 13 101 10 [1,8,0,0,6,4,0,7,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step120595
  decide +kernel

theorem step30970 : Forces 13 101 9 [1,8,0,0,6,4,0,7,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65600
  decide +kernel

theorem step65601 : Forces 13 101 10 [1,0,8,0,6,4,0,7,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step65602 : Forces 13 101 10 [1,9,8,0,6,4,0,7,0,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65603 : Forces 13 101 10 [1,0,8,9,6,4,0,7,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65604 : Forces 13 101 10 [1,0,8,0,6,4,9,7,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step65605 : Forces 13 101 10 [1,0,8,0,6,4,0,7,9,0,2,3] [] Required := by
  refine priced 10000 [(278,p 0x19314918a41324e612728f1883162882),(278,p 0x19314918a41324e612728f1883122082),(555,p 0x19314918a41324e610728d1883122082),(1389,p 0xa1082)] ?_
  decide +kernel

theorem step280105 : Forces 13 101 13 [1,0,8,0,6,4,0,7,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step435554 : Forces 13 101 16 [1,12,8,0,6,4,0,7,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435555 : Forces 13 101 16 [1,12,8,15,6,4,0,7,0,9,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step445673 : Forces 13 101 17 [1,12,8,0,6,4,15,7,0,9,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445674 : Forces 13 101 17 [1,12,8,16,6,4,15,7,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step445675 : Forces 13 101 17 [1,12,8,0,6,4,15,7,16,9,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step435556 : Forces 13 101 16 [1,12,8,0,6,4,15,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step445673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435557 : Forces 13 101 16 [1,12,8,0,6,4,0,7,15,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x890730839468c41842082102)] ?_
  decide +kernel

theorem step411490 : Forces 13 101 15 [1,12,8,0,6,4,0,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step435554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435555⟩, True.intro⟩, True.intro⟩, step435556⟩, True.intro⟩, step435557⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step363766 : Forces 13 101 14 [1,12,8,0,6,4,0,7,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411490
  decide +kernel

theorem step280106 : Forces 13 101 13 [1,12,8,0,6,4,0,7,0,9,2,3] [] Required := by
  refine advance 0 2 ?_ step363766
  decide +kernel

theorem step280107 : Forces 13 101 13 [1,0,8,12,6,4,0,7,0,9,2,3] [] Required := by
  refine priced 10000 [(833,p 0x3262504c939841ca1ce4162882),(834,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step280108 : Forces 13 101 13 [1,0,8,0,6,4,12,7,0,9,2,3] [] Required := by
  refine priced 50 [(1,p 0x19312812938d14830e1882),(9,p 0xb92940d14830e1882),(5,p 0x25290a1082)] ?_
  decide +kernel

theorem step280109 : Forces 13 101 13 [1,0,8,0,6,4,0,7,12,9,2,3] [] Required := by
  refine priced 17 [(1,p 0x1524e610728f1883162882),(1,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step192030 : Forces 13 101 12 [1,0,8,0,6,4,0,7,0,9,2,3] [] Required := by
  refine splitGap ?_ step280105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step280106⟩, True.intro⟩, step280107⟩, True.intro⟩, True.intro⟩, step280108⟩, True.intro⟩, step280109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120596 : Forces 13 101 11 [1,0,8,0,6,4,0,7,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step192030
  decide +kernel

theorem step65606 : Forces 13 101 10 [1,0,8,0,6,4,0,7,0,9,2,3] [] Required := by
  refine advance 4 6 ?_ step120596
  decide +kernel

theorem step30971 : Forces 13 101 9 [1,0,8,0,6,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step65601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65602⟩, True.intro⟩, step65603⟩, True.intro⟩, True.intro⟩, step65604⟩, True.intro⟩, step65605⟩, step65606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30972 : Forces 13 101 9 [1,0,0,8,6,4,0,7,0,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step30973 : Forces 13 101 9 [1,0,0,0,6,4,8,7,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30974 : Forces 13 101 9 [1,0,0,0,6,4,0,7,8,0,2,3] [] Required := by
  refine priced 10001 [(741,p 0x32629231482649cc24e51e6962882),(370,p 0x32629231482641cc20e51a58e1882),(741,p 0x38a1082),(555,p 0xa1082)] ?_
  decide +kernel

theorem step30975 : Forces 13 101 9 [1,0,0,0,6,4,0,7,0,8,2,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step14125 : Forces 13 101 8 [1,0,0,0,6,4,0,7,0,0,2,3] [] Required := by
  refine splitGap ?_ step30969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30970⟩, step30971⟩, step30972⟩, True.intro⟩, True.intro⟩, step30973⟩, True.intro⟩, step30974⟩, step30975⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
