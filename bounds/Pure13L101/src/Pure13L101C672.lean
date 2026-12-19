import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30721 : Forces 13 101 9 [1,0,7,0,4,6,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step190621 : Forces 13 101 12 [1,8,7,0,4,6,0,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step190622 : Forces 13 101 12 [1,8,7,11,4,6,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step278495 : Forces 13 101 13 [1,8,7,0,4,6,11,0,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step278496 : Forces 13 101 13 [1,8,7,12,4,6,11,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362825 : Forces 13 101 14 [1,8,7,0,4,6,11,12,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362826 : Forces 13 101 14 [1,8,7,13,4,6,11,12,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step411025 : Forces 13 101 15 [1,8,7,0,4,6,11,12,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411026 : Forces 13 101 15 [1,8,7,14,4,6,11,12,13,0,2,3] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step411027 : Forces 13 101 15 [1,8,7,0,4,6,11,12,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362827 : Forces 13 101 14 [1,8,7,0,4,6,11,12,13,0,2,3] [] Required := by
  refine splitGap ?_ step411025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362828 : Forces 13 101 14 [1,8,7,0,4,6,11,12,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278497 : Forces 13 101 13 [1,8,7,0,4,6,11,12,0,0,2,3] [] Required := by
  refine splitGap ?_ step362825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362827⟩, step362828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362829 : Forces 13 101 14 [1,8,7,0,4,6,11,0,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362830 : Forces 13 101 14 [1,8,7,13,4,6,11,0,12,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step411028 : Forces 13 101 15 [1,8,7,0,4,6,11,13,12,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411029 : Forces 13 101 15 [1,8,7,14,4,6,11,13,12,0,2,3] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step411030 : Forces 13 101 15 [1,8,7,0,4,6,11,13,12,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362831 : Forces 13 101 14 [1,8,7,0,4,6,11,13,12,0,2,3] [] Required := by
  refine splitGap ?_ step411028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362832 : Forces 13 101 14 [1,8,7,0,4,6,11,0,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278498 : Forces 13 101 13 [1,8,7,0,4,6,11,0,12,0,2,3] [] Required := by
  refine splitGap ?_ step362829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362831⟩, True.intro⟩, step362832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278499 : Forces 13 101 13 [1,8,7,0,4,6,11,0,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190623 : Forces 13 101 12 [1,8,7,0,4,6,11,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step278495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278497⟩, step278498⟩, step278499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278500 : Forces 13 101 13 [1,8,7,0,4,6,0,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278501 : Forces 13 101 13 [1,8,7,12,4,6,0,11,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362833 : Forces 13 101 14 [1,8,7,0,4,6,12,11,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362834 : Forces 13 101 14 [1,8,7,13,4,6,12,11,0,0,2,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step411031 : Forces 13 101 15 [1,8,7,0,4,6,12,11,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411032 : Forces 13 101 15 [1,8,7,14,4,6,12,11,13,0,2,3] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step411033 : Forces 13 101 15 [1,8,7,0,4,6,12,11,13,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362835 : Forces 13 101 14 [1,8,7,0,4,6,12,11,13,0,2,3] [] Required := by
  refine splitGap ?_ step411031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411032⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362836 : Forces 13 101 14 [1,8,7,0,4,6,12,11,0,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278502 : Forces 13 101 13 [1,8,7,0,4,6,12,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step362833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362835⟩, step362836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362837 : Forces 13 101 14 [1,8,7,0,4,6,0,11,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362838 : Forces 13 101 14 [1,8,7,13,4,6,0,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362839 : Forces 13 101 14 [1,8,7,0,4,6,13,11,12,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362840 : Forces 13 101 14 [1,8,7,0,4,6,0,11,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278503 : Forces 13 101 13 [1,8,7,0,4,6,0,11,12,0,2,3] [] Required := by
  refine splitGap ?_ step362837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362838⟩, True.intro⟩, True.intro⟩, step362839⟩, True.intro⟩, True.intro⟩, step362840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278504 : Forces 13 101 13 [1,8,7,0,4,6,0,11,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step190624 : Forces 13 101 12 [1,8,7,0,4,6,0,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step278500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278501⟩, True.intro⟩, True.intro⟩, step278502⟩, True.intro⟩, step278503⟩, step278504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278505 : Forces 13 101 13 [1,8,7,0,4,6,0,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step278506 : Forces 13 101 13 [1,8,7,12,4,6,0,0,11,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362841 : Forces 13 101 14 [1,8,7,0,4,6,12,0,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362842 : Forces 13 101 14 [1,8,7,13,4,6,12,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411034 : Forces 13 101 15 [1,8,7,0,4,6,12,13,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411035 : Forces 13 101 15 [1,8,7,14,4,6,12,13,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step411036 : Forces 13 101 15 [1,8,7,0,4,6,12,13,11,14,2,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step362843 : Forces 13 101 14 [1,8,7,0,4,6,12,13,11,0,2,3] [] Required := by
  refine splitGap ?_ step411034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362844 : Forces 13 101 14 [1,8,7,0,4,6,12,0,11,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step278507 : Forces 13 101 13 [1,8,7,0,4,6,12,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step362841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362843⟩, True.intro⟩, step362844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362845 : Forces 13 101 14 [1,8,7,0,4,6,0,12,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362846 : Forces 13 101 14 [1,8,7,13,4,6,0,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step362847 : Forces 13 101 14 [1,8,7,0,4,6,13,12,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362848 : Forces 13 101 14 [1,8,7,0,4,6,0,12,11,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278508 : Forces 13 101 13 [1,8,7,0,4,6,0,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step362845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362846⟩, True.intro⟩, True.intro⟩, step362847⟩, True.intro⟩, True.intro⟩, step362848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278509 : Forces 13 101 13 [1,8,7,0,4,6,0,0,11,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step190625 : Forces 13 101 12 [1,8,7,0,4,6,0,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278506⟩, True.intro⟩, True.intro⟩, step278507⟩, step278508⟩, True.intro⟩, step278509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190626 : Forces 13 101 12 [1,8,7,0,4,6,0,0,0,11,2,3] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step119793 : Forces 13 101 11 [1,8,7,0,4,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190622⟩, True.intro⟩, True.intro⟩, step190623⟩, step190624⟩, step190625⟩, step190626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65075 : Forces 13 101 10 [1,8,7,0,4,6,0,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119793
  decide +kernel

theorem step30722 : Forces 13 101 9 [1,8,7,0,4,6,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65075
  decide +kernel

theorem step30723 : Forces 13 101 9 [1,0,7,8,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step65076 : Forces 13 101 10 [1,0,7,0,4,6,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65077 : Forces 13 101 10 [1,9,7,0,4,6,8,0,0,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65078 : Forces 13 101 10 [1,0,7,9,4,6,8,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step65079 : Forces 13 101 10 [1,0,7,0,4,6,8,9,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step190627 : Forces 13 101 12 [1,0,7,0,4,6,8,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step190628 : Forces 13 101 12 [1,11,7,0,4,6,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step190629 : Forces 13 101 12 [1,0,7,11,4,6,8,0,9,0,2,3] [] Required := by
  refine collision 2 4 4 7 18 ?_
  decide +kernel

theorem step190630 : Forces 13 101 12 [1,0,7,0,4,6,8,11,9,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0xc98a48c520628e314616a29320831e3882),(689,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step190631 : Forces 13 101 12 [1,0,7,0,4,6,8,0,9,11,2,3] [] Required := by
  refine priced 9998 [(161,p 0x32620e310618829320831a3082),(613,p 0x990838f18830e1882),(1484,p 0x26420e14840e1882)] ?_
  decide +kernel

theorem step119794 : Forces 13 101 11 [1,0,7,0,4,6,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190628⟩, True.intro⟩, step190629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190630⟩, True.intro⟩, step190631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65080 : Forces 13 101 10 [1,0,7,0,4,6,8,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119794
  decide +kernel

theorem step65081 : Forces 13 101 10 [1,0,7,0,4,6,8,0,0,9,2,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step30724 : Forces 13 101 9 [1,0,7,0,4,6,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65077⟩, True.intro⟩, step65078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65079⟩, step65080⟩, step65081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65082 : Forces 13 101 10 [1,0,7,0,4,6,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step65083 : Forces 13 101 10 [1,9,7,0,4,6,0,8,0,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65084 : Forces 13 101 10 [1,0,7,9,4,6,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step65085 : Forces 13 101 10 [1,0,7,0,4,6,9,8,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step190632 : Forces 13 101 12 [1,0,7,0,4,6,0,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step362849 : Forces 13 101 14 [1,11,7,0,4,6,0,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362850 : Forces 13 101 14 [1,11,7,13,4,6,0,8,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step362851 : Forces 13 101 14 [1,11,7,0,4,6,13,8,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step362852 : Forces 13 101 14 [1,11,7,0,4,6,0,8,9,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step278510 : Forces 13 101 13 [1,11,7,0,4,6,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step362849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362850⟩, True.intro⟩, True.intro⟩, step362851⟩, True.intro⟩, True.intro⟩, step362852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190633 : Forces 13 101 12 [1,11,7,0,4,6,0,8,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step278510
  decide +kernel

theorem step190634 : Forces 13 101 12 [1,0,7,11,4,6,0,8,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step190635 : Forces 13 101 12 [1,0,7,0,4,6,11,8,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step190636 : Forces 13 101 12 [1,0,7,0,4,6,0,8,9,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step119795 : Forces 13 101 11 [1,0,7,0,4,6,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step190632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190633⟩, True.intro⟩, step190634⟩, True.intro⟩, True.intro⟩, step190635⟩, True.intro⟩, True.intro⟩, step190636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65086 : Forces 13 101 10 [1,0,7,0,4,6,0,8,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119795
  decide +kernel

theorem step278511 : Forces 13 101 13 [1,0,7,0,4,6,0,8,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step435344 : Forces 13 101 16 [1,12,7,0,4,6,0,8,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435345 : Forces 13 101 16 [1,12,7,15,4,6,0,8,0,9,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step445607 : Forces 13 101 17 [1,12,7,0,4,6,15,8,0,9,2,3] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step445608 : Forces 13 101 17 [1,12,7,16,4,6,15,8,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step445609 : Forces 13 101 17 [1,12,7,0,4,6,15,8,16,9,2,3] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step435346 : Forces 13 101 16 [1,12,7,0,4,6,15,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step445607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435347 : Forces 13 101 16 [1,12,7,0,4,6,0,8,15,9,2,3] [] Required := by
  refine priced 8 [(1,p 0x890730839468c41842082102)] ?_
  decide +kernel

theorem step411037 : Forces 13 101 15 [1,12,7,0,4,6,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step435344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435345⟩, True.intro⟩, True.intro⟩, step435346⟩, True.intro⟩, step435347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362853 : Forces 13 101 14 [1,12,7,0,4,6,0,8,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411037
  decide +kernel

theorem step278512 : Forces 13 101 13 [1,12,7,0,4,6,0,8,0,9,2,3] [] Required := by
  refine advance 0 2 ?_ step362853
  decide +kernel

theorem step278513 : Forces 13 101 13 [1,0,7,12,4,6,0,8,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step278514 : Forces 13 101 13 [1,0,7,0,4,6,12,8,0,9,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xc92940d18830e1882),(1666,p 0x25290a1082)] ?_
  decide +kernel

theorem step278515 : Forces 13 101 13 [1,0,7,0,4,6,0,8,12,9,2,3] [] Required := by
  refine priced 17 [(1,p 0x1524e610728f1883162882),(1,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step190637 : Forces 13 101 12 [1,0,7,0,4,6,0,8,0,9,2,3] [] Required := by
  refine splitGap ?_ step278511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step278512⟩, True.intro⟩, step278513⟩, True.intro⟩, True.intro⟩, step278514⟩, True.intro⟩, step278515⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119796 : Forces 13 101 11 [1,0,7,0,4,6,0,8,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step190637
  decide +kernel

theorem step65087 : Forces 13 101 10 [1,0,7,0,4,6,0,8,0,9,2,3] [] Required := by
  refine advance 4 6 ?_ step119796
  decide +kernel

theorem step30725 : Forces 13 101 9 [1,0,7,0,4,6,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step65082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65083⟩, True.intro⟩, step65084⟩, True.intro⟩, True.intro⟩, step65085⟩, True.intro⟩, step65086⟩, step65087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65088 : Forces 13 101 10 [1,0,7,0,4,6,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step65089 : Forces 13 101 10 [1,9,7,0,4,6,0,0,8,0,2,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step65090 : Forces 13 101 10 [1,0,7,9,4,6,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step190638 : Forces 13 101 12 [1,0,7,0,4,6,9,0,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step190639 : Forces 13 101 12 [1,11,7,0,4,6,9,0,8,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step190640 : Forces 13 101 12 [1,0,7,11,4,6,9,0,8,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step190641 : Forces 13 101 12 [1,0,7,0,4,6,9,11,8,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step190642 : Forces 13 101 12 [1,0,7,0,4,6,9,0,8,11,2,3] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step119797 : Forces 13 101 11 [1,0,7,0,4,6,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step190638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190639⟩, True.intro⟩, step190640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190641⟩, True.intro⟩, step190642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65091 : Forces 13 101 10 [1,0,7,0,4,6,9,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119797
  decide +kernel

theorem step190643 : Forces 13 101 12 [1,0,7,0,4,6,0,9,8,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step362854 : Forces 13 101 14 [1,11,7,0,4,6,0,9,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362855 : Forces 13 101 14 [1,11,7,13,4,6,0,9,8,0,2,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step362856 : Forces 13 101 14 [1,11,7,0,4,6,13,9,8,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step362857 : Forces 13 101 14 [1,11,7,0,4,6,0,9,8,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step278516 : Forces 13 101 13 [1,11,7,0,4,6,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step362854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362855⟩, True.intro⟩, True.intro⟩, step362856⟩, True.intro⟩, True.intro⟩, step362857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190644 : Forces 13 101 12 [1,11,7,0,4,6,0,9,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step278516
  decide +kernel

theorem step190645 : Forces 13 101 12 [1,0,7,11,4,6,0,9,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step190646 : Forces 13 101 12 [1,0,7,0,4,6,11,9,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step190647 : Forces 13 101 12 [1,0,7,0,4,6,0,9,8,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step119798 : Forces 13 101 11 [1,0,7,0,4,6,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step190643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190644⟩, True.intro⟩, step190645⟩, True.intro⟩, True.intro⟩, step190646⟩, True.intro⟩, True.intro⟩, step190647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65092 : Forces 13 101 10 [1,0,7,0,4,6,0,9,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119798
  decide +kernel

theorem step65093 : Forces 13 101 10 [1,0,7,0,4,6,0,0,8,9,2,3] [] Required := by
  refine priced 10 [(2,p 0x4d120e60e728d14830e1882),(1,p 0x21080a1082)] ?_
  decide +kernel

theorem step30726 : Forces 13 101 9 [1,0,7,0,4,6,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step65088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65089⟩, True.intro⟩, step65090⟩, True.intro⟩, True.intro⟩, step65091⟩, step65092⟩, True.intro⟩, step65093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30727 : Forces 13 101 9 [1,0,7,0,4,6,0,0,0,8,2,3] [] Required := by
  refine collision 4 6 9 11 10 ?_
  decide +kernel

theorem step14065 : Forces 13 101 8 [1,0,7,0,4,6,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30722⟩, True.intro⟩, step30723⟩, True.intro⟩, True.intro⟩, step30724⟩, step30725⟩, step30726⟩, step30727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14066 : Forces 13 101 8 [1,0,0,7,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(110,p 0x65965724e612728939079a3082),(659,p 0x65965324e610728839069a3082),(660,p 0x194d13c739838a1082),(439,p 0x174d11ce70a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step30728 : Forces 13 101 9 [1,0,0,0,4,6,7,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c21051e5962882),(1,p 0x32ca64a0e21061a4922082),(1,p 0x194d321071638e1882)] ?_
  decide +kernel

theorem step190648 : Forces 13 101 12 [1,8,0,0,4,6,7,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step190649 : Forces 13 101 12 [1,8,11,0,4,6,7,0,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x65344841c2908),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step190650 : Forces 13 101 12 [1,8,0,11,4,6,7,0,0,0,2,3] [] Required := by
  refine priced 5002 [(278,p 0x19659250712830941442083c618830c2),(833,p 0x65344841c18c6)] ?_
  decide +kernel

theorem step190651 : Forces 13 101 12 [1,8,0,0,4,6,7,11,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x32992940d1c318818c2)] ?_
  decide +kernel

theorem step278517 : Forces 13 101 13 [1,8,0,0,4,6,7,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step411038 : Forces 13 101 15 [1,8,12,0,4,6,7,0,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411039 : Forces 13 101 15 [1,8,12,14,4,6,7,0,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step411040 : Forces 13 101 15 [1,8,12,0,4,6,7,14,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step411041 : Forces 13 101 15 [1,8,12,0,4,6,7,0,11,14,2,3] [] Required := by
  refine priced 2 [(1,p 0x84202908)] ?_
  decide +kernel

theorem step362858 : Forces 13 101 14 [1,8,12,0,4,6,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step411038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411040⟩, True.intro⟩, step411041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278518 : Forces 13 101 13 [1,8,12,0,4,6,7,0,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step362858
  decide +kernel

theorem step278519 : Forces 13 101 13 [1,8,0,12,4,6,7,0,11,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step411042 : Forces 13 101 15 [1,8,0,0,4,6,7,12,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step411043 : Forces 13 101 15 [1,8,14,0,4,6,7,12,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step411044 : Forces 13 101 15 [1,8,0,14,4,6,7,12,11,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262922c318818c2)] ?_
  decide +kernel

theorem step411045 : Forces 13 101 15 [1,8,0,0,4,6,7,12,11,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step362859 : Forces 13 101 14 [1,8,0,0,4,6,7,12,11,0,2,3] [] Required := by
  refine splitGap ?_ step411042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411043⟩, step411044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278520 : Forces 13 101 13 [1,8,0,0,4,6,7,12,11,0,2,3] [] Required := by
  refine advance 5 7 ?_ step362859
  decide +kernel

theorem step278521 : Forces 13 101 13 [1,8,0,0,4,6,7,0,11,12,2,3] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step190652 : Forces 13 101 12 [1,8,0,0,4,6,7,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278518⟩, step278519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278520⟩, True.intro⟩, step278521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190653 : Forces 13 101 12 [1,8,0,0,4,6,7,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119799 : Forces 13 101 11 [1,8,0,0,4,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190649⟩, step190650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190651⟩, step190652⟩, step190653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65094 : Forces 13 101 10 [1,8,0,0,4,6,7,0,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119799
  decide +kernel

theorem step30729 : Forces 13 101 9 [1,8,0,0,4,6,7,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65094
  decide +kernel

theorem step65095 : Forces 13 101 10 [1,0,8,0,4,6,7,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step65096 : Forces 13 101 10 [1,9,8,0,4,6,7,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step65097 : Forces 13 101 10 [1,0,8,9,4,6,7,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step65098 : Forces 13 101 10 [1,0,8,0,4,6,7,9,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step190654 : Forces 13 101 12 [1,0,8,0,4,6,7,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step411046 : Forces 13 101 15 [1,11,8,0,4,6,7,0,9,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step411047 : Forces 13 101 15 [1,11,8,14,4,6,7,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step411048 : Forces 13 101 15 [1,11,8,0,4,6,7,14,9,0,2,3] [] Required := by
  refine priced 10005 [(286,p 0x19314918a40b51c88e41862083102),(1143,p 0x1931491a2906)] ?_
  decide +kernel

theorem step411049 : Forces 13 101 15 [1,11,8,0,4,6,7,0,9,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step362860 : Forces 13 101 14 [1,11,8,0,4,6,7,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step411046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411048⟩, True.intro⟩, step411049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278522 : Forces 13 101 13 [1,11,8,0,4,6,7,0,9,0,2,3] [] Required := by
  refine advance 5 7 ?_ step362860
  decide +kernel

theorem step190655 : Forces 13 101 12 [1,11,8,0,4,6,7,0,9,0,2,3] [] Required := by
  refine advance 0 2 ?_ step278522
  decide +kernel

theorem step190656 : Forces 13 101 12 [1,0,8,11,4,6,7,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step190657 : Forces 13 101 12 [1,0,8,0,4,6,7,11,9,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0xc98a48c520628e314616a29320831e3882),(689,p 0xc98a48d14830e1882)] ?_
  decide +kernel

theorem step190658 : Forces 13 101 12 [1,0,8,0,4,6,7,0,9,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step119800 : Forces 13 101 11 [1,0,8,0,4,6,7,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step190655⟩, True.intro⟩, step190656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190657⟩, True.intro⟩, step190658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65099 : Forces 13 101 10 [1,0,8,0,4,6,7,0,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step119800
  decide +kernel

theorem step65100 : Forces 13 101 10 [1,0,8,0,4,6,7,0,0,9,2,3] [] Required := by
  refine priced 40 [(1,p 0xcb24a0e250612828f1c831a3082),(1,p 0xca64a0e210610828d18830e1882),(5,p 0x5d3210710830d10830e1882),(3,p 0x1321080a1082)] ?_
  decide +kernel

theorem step30730 : Forces 13 101 9 [1,0,8,0,4,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65096⟩, True.intro⟩, step65097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65098⟩, step65099⟩, step65100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30731 : Forces 13 101 9 [1,0,0,8,4,6,7,0,0,0,2,3] [] Required := by
  refine priced 9999 [(294,p 0x32cb2620e250612828841079a3082),(147,p 0x32cae4a0e21061082884106962882),(735,p 0xcb299283884184922082),(295,p 0x65344841c38a1082)] ?_
  decide +kernel

theorem step30732 : Forces 13 101 9 [1,0,0,0,4,6,7,8,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step30733 : Forces 13 101 9 [1,0,0,0,4,6,7,0,8,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c21051e58e1882),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step30734 : Forces 13 101 9 [1,0,0,0,4,6,7,0,0,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14067 : Forces 13 101 8 [1,0,0,0,4,6,7,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30729⟩, step30730⟩, step30731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step30732⟩, step30733⟩, step30734⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
