import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41973 : Forces 13 101 9 [1,0,4,0,0,7,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step148236 : Forces 13 101 11 [1,8,4,0,0,7,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step148237 : Forces 13 101 11 [1,8,4,10,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step225991 : Forces 13 101 12 [1,8,4,0,10,7,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step225992 : Forces 13 101 12 [1,8,4,11,10,7,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step225993 : Forces 13 101 12 [1,8,4,0,10,7,11,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step225994 : Forces 13 101 12 [1,8,4,0,10,7,0,6,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step225995 : Forces 13 101 12 [1,8,4,0,10,7,0,6,0,11,3,2] [] Required := by
  refine priced 10000 [(2143,p 0x99294111ce6122106),(2143,p 0x264a501ce7122106),(714,p 0x4a521ce7122106),(714,p 0x94a439ce)] ?_
  decide +kernel

theorem step148238 : Forces 13 101 11 [1,8,4,0,10,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step225991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225992⟩, True.intro⟩, True.intro⟩, step225993⟩, True.intro⟩, step225994⟩, step225995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148239 : Forces 13 101 11 [1,8,4,0,0,7,10,6,0,0,3,2] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a45922106),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step225996 : Forces 13 101 12 [1,8,4,0,0,7,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step225997 : Forces 13 101 12 [1,8,4,11,0,7,0,6,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step424636 : Forces 13 101 15 [1,8,4,0,11,7,0,6,10,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step424637 : Forces 13 101 15 [1,8,4,14,11,7,0,6,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step441571 : Forces 13 101 16 [1,8,4,0,11,7,14,6,10,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441572 : Forces 13 101 16 [1,8,4,15,11,7,14,6,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step441573 : Forces 13 101 16 [1,8,4,0,11,7,14,6,10,15,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step424638 : Forces 13 101 15 [1,8,4,0,11,7,14,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step441571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441572⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424639 : Forces 13 101 15 [1,8,4,0,11,7,0,6,10,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step387764 : Forces 13 101 14 [1,8,4,0,11,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step424636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424637⟩, True.intro⟩, True.intro⟩, step424638⟩, True.intro⟩, True.intro⟩, step424639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318929 : Forces 13 101 13 [1,8,4,0,11,7,0,6,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step387764
  decide +kernel

theorem step225998 : Forces 13 101 12 [1,8,4,0,11,7,0,6,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step318929
  decide +kernel

theorem step225999 : Forces 13 101 12 [1,8,4,0,0,7,11,6,10,0,3,2] [] Required := by
  refine priced 2 [(1,p 0xb5286922106)] ?_
  decide +kernel

theorem step226000 : Forces 13 101 12 [1,8,4,0,0,7,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148240 : Forces 13 101 11 [1,8,4,0,0,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step225996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225997⟩, step225998⟩, True.intro⟩, step225999⟩, True.intro⟩, True.intro⟩, step226000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148241 : Forces 13 101 11 [1,8,4,0,0,7,0,6,0,10,3,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step86750 : Forces 13 101 10 [1,8,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148237⟩, step148238⟩, True.intro⟩, step148239⟩, True.intro⟩, step148240⟩, step148241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41974 : Forces 13 101 9 [1,8,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step86750
  decide +kernel

theorem step86751 : Forces 13 101 10 [1,0,4,8,0,7,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step86752 : Forces 13 101 10 [1,9,4,8,0,7,0,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step86753 : Forces 13 101 10 [1,0,4,8,9,7,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step148242 : Forces 13 101 11 [1,0,4,8,0,7,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148243 : Forces 13 101 11 [1,10,4,8,0,7,9,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148244 : Forces 13 101 11 [1,0,4,8,10,7,9,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step148245 : Forces 13 101 11 [1,0,4,8,0,7,9,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148246 : Forces 13 101 11 [1,0,4,8,0,7,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86754 : Forces 13 101 10 [1,0,4,8,0,7,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148243⟩, True.intro⟩, True.intro⟩, step148244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148245⟩, step148246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148247 : Forces 13 101 11 [1,0,4,8,0,7,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148248 : Forces 13 101 11 [1,10,4,8,0,7,0,6,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148249 : Forces 13 101 11 [1,0,4,8,10,7,0,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step226001 : Forces 13 101 12 [1,0,4,8,0,7,10,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226002 : Forces 13 101 12 [1,11,4,8,0,7,10,6,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step226003 : Forces 13 101 12 [1,0,4,8,11,7,10,6,9,0,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step226004 : Forces 13 101 12 [1,0,4,8,0,7,10,6,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148250 : Forces 13 101 11 [1,0,4,8,0,7,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step226001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226002⟩, True.intro⟩, True.intro⟩, step226003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148251 : Forces 13 101 11 [1,0,4,8,0,7,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86755 : Forces 13 101 10 [1,0,4,8,0,7,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step148247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148248⟩, True.intro⟩, True.intro⟩, step148249⟩, True.intro⟩, step148250⟩, True.intro⟩, True.intro⟩, step148251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86756 : Forces 13 101 10 [1,0,4,8,0,7,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41975 : Forces 13 101 9 [1,0,4,8,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86752⟩, True.intro⟩, True.intro⟩, step86753⟩, True.intro⟩, step86754⟩, True.intro⟩, step86755⟩, step86756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86757 : Forces 13 101 10 [1,0,4,0,8,7,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step226005 : Forces 13 101 12 [1,9,4,0,8,7,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step226006 : Forces 13 101 12 [1,9,4,11,8,7,0,6,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step318930 : Forces 13 101 13 [1,9,4,0,8,7,11,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step318931 : Forces 13 101 13 [1,9,4,12,8,7,11,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step318932 : Forces 13 101 13 [1,9,4,0,8,7,11,6,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step318933 : Forces 13 101 13 [1,9,4,0,8,7,11,6,0,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step226007 : Forces 13 101 12 [1,9,4,0,8,7,11,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step318930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318932⟩, step318933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318934 : Forces 13 101 13 [1,9,4,0,8,7,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318935 : Forces 13 101 13 [1,9,4,12,8,7,0,6,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step448392 : Forces 13 101 17 [1,9,4,0,8,7,12,6,11,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448393 : Forces 13 101 17 [1,9,4,16,8,7,12,6,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step448394 : Forces 13 101 17 [1,9,4,0,8,7,12,6,11,16,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step441574 : Forces 13 101 16 [1,9,4,0,8,7,12,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step448392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424640 : Forces 13 101 15 [1,9,4,0,8,7,12,6,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step441574
  decide +kernel

theorem step387765 : Forces 13 101 14 [1,9,4,0,8,7,12,6,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step424640
  decide +kernel

theorem step318936 : Forces 13 101 13 [1,9,4,0,8,7,12,6,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step387765
  decide +kernel

theorem step318937 : Forces 13 101 13 [1,9,4,0,8,7,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step226008 : Forces 13 101 12 [1,9,4,0,8,7,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step318934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318935⟩, True.intro⟩, True.intro⟩, step318936⟩, True.intro⟩, True.intro⟩, step318937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226009 : Forces 13 101 12 [1,9,4,0,8,7,0,6,0,11,3,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step148252 : Forces 13 101 11 [1,9,4,0,8,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step226005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step226006⟩, True.intro⟩, True.intro⟩, step226007⟩, True.intro⟩, step226008⟩, step226009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86758 : Forces 13 101 10 [1,9,4,0,8,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step148252
  decide +kernel

theorem step86759 : Forces 13 101 10 [1,0,4,9,8,7,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step86760 : Forces 13 101 10 [1,0,4,0,8,7,9,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step86761 : Forces 13 101 10 [1,0,4,0,8,7,0,6,9,0,3,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step148253 : Forces 13 101 11 [1,0,4,0,8,7,0,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step148254 : Forces 13 101 11 [1,10,4,0,8,7,0,6,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step148255 : Forces 13 101 11 [1,0,4,10,8,7,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step226010 : Forces 13 101 12 [1,0,4,0,8,7,10,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step226011 : Forces 13 101 12 [1,11,4,0,8,7,10,6,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step226012 : Forces 13 101 12 [1,0,4,11,8,7,10,6,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step226013 : Forces 13 101 12 [1,0,4,0,8,7,10,6,11,9,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step148256 : Forces 13 101 11 [1,0,4,0,8,7,10,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step226010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226011⟩, True.intro⟩, step226012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148257 : Forces 13 101 11 [1,0,4,0,8,7,0,6,10,9,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86762 : Forces 13 101 10 [1,0,4,0,8,7,0,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step148253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148254⟩, True.intro⟩, step148255⟩, True.intro⟩, True.intro⟩, step148256⟩, True.intro⟩, step148257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41976 : Forces 13 101 9 [1,0,4,0,8,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86758⟩, True.intro⟩, step86759⟩, True.intro⟩, True.intro⟩, step86760⟩, True.intro⟩, step86761⟩, step86762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86763 : Forces 13 101 10 [1,0,4,0,0,7,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step86764 : Forces 13 101 10 [1,9,4,0,0,7,8,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step148258 : Forces 13 101 11 [1,0,4,9,0,7,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148259 : Forces 13 101 11 [1,10,4,9,0,7,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148260 : Forces 13 101 11 [1,0,4,9,10,7,8,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step226014 : Forces 13 101 12 [1,0,4,9,0,7,8,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226015 : Forces 13 101 12 [1,11,4,9,0,7,8,6,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step226016 : Forces 13 101 12 [1,0,4,9,11,7,8,6,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step226017 : Forces 13 101 12 [1,0,4,9,0,7,8,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step148261 : Forces 13 101 11 [1,0,4,9,0,7,8,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step226014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226015⟩, True.intro⟩, True.intro⟩, step226016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148262 : Forces 13 101 11 [1,0,4,9,0,7,8,6,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86765 : Forces 13 101 10 [1,0,4,9,0,7,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148259⟩, True.intro⟩, True.intro⟩, step148260⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148261⟩, step148262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148263 : Forces 13 101 11 [1,0,4,0,9,7,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step148264 : Forces 13 101 11 [1,10,4,0,9,7,8,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148265 : Forces 13 101 11 [1,0,4,10,9,7,8,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step148266 : Forces 13 101 11 [1,0,4,0,9,7,8,6,10,0,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step148267 : Forces 13 101 11 [1,0,4,0,9,7,8,6,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86766 : Forces 13 101 10 [1,0,4,0,9,7,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148264⟩, True.intro⟩, step148265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148266⟩, step148267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86767 : Forces 13 101 10 [1,0,4,0,0,7,8,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step86768 : Forces 13 101 10 [1,0,4,0,0,7,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41977 : Forces 13 101 9 [1,0,4,0,0,7,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86764⟩, True.intro⟩, step86765⟩, step86766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86767⟩, step86768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86769 : Forces 13 101 10 [1,0,4,0,0,7,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step86770 : Forces 13 101 10 [1,9,4,0,0,7,0,6,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step148268 : Forces 13 101 11 [1,0,4,9,0,7,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148269 : Forces 13 101 11 [1,10,4,9,0,7,0,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148270 : Forces 13 101 11 [1,0,4,9,10,7,0,6,8,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step226018 : Forces 13 101 12 [1,0,4,9,0,7,10,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226019 : Forces 13 101 12 [1,11,4,9,0,7,10,6,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step226020 : Forces 13 101 12 [1,0,4,9,11,7,10,6,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step226021 : Forces 13 101 12 [1,0,4,9,0,7,10,6,8,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148271 : Forces 13 101 11 [1,0,4,9,0,7,10,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step226018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226019⟩, True.intro⟩, True.intro⟩, step226020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148272 : Forces 13 101 11 [1,0,4,9,0,7,0,6,8,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step86771 : Forces 13 101 10 [1,0,4,9,0,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148269⟩, True.intro⟩, True.intro⟩, step148270⟩, True.intro⟩, step148271⟩, True.intro⟩, True.intro⟩, step148272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148273 : Forces 13 101 11 [1,0,4,0,9,7,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step148274 : Forces 13 101 11 [1,10,4,0,9,7,0,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148275 : Forces 13 101 11 [1,0,4,10,9,7,0,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step148276 : Forces 13 101 11 [1,0,4,0,9,7,10,6,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148277 : Forces 13 101 11 [1,0,4,0,9,7,0,6,8,10,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1320e610728d1883122082),(834,p 0x890730b10830e1882),(833,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step86772 : Forces 13 101 10 [1,0,4,0,9,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148274⟩, True.intro⟩, step148275⟩, True.intro⟩, True.intro⟩, step148276⟩, True.intro⟩, True.intro⟩, step148277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148278 : Forces 13 101 11 [1,0,4,0,0,7,9,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148279 : Forces 13 101 11 [1,10,4,0,0,7,9,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148280 : Forces 13 101 11 [1,0,4,10,0,7,9,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step226022 : Forces 13 101 12 [1,0,4,0,10,7,9,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226023 : Forces 13 101 12 [1,11,4,0,10,7,9,6,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226024 : Forces 13 101 12 [1,0,4,11,10,7,9,6,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step226025 : Forces 13 101 12 [1,0,4,0,10,7,9,6,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148281 : Forces 13 101 11 [1,0,4,0,10,7,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step226022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226023⟩, True.intro⟩, step226024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148282 : Forces 13 101 11 [1,0,4,0,0,7,9,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86773 : Forces 13 101 10 [1,0,4,0,0,7,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148279⟩, True.intro⟩, step148280⟩, step148281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86774 : Forces 13 101 10 [1,0,4,0,0,7,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step41978 : Forces 13 101 9 [1,0,4,0,0,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step86769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86770⟩, True.intro⟩, step86771⟩, step86772⟩, True.intro⟩, step86773⟩, True.intro⟩, True.intro⟩, step86774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86775 : Forces 13 101 10 [1,0,4,0,0,7,0,6,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step86776 : Forces 13 101 10 [1,9,4,0,0,7,0,6,0,8,3,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step86777 : Forces 13 101 10 [1,0,4,9,0,7,0,6,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step148283 : Forces 13 101 11 [1,0,4,0,9,7,0,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step148284 : Forces 13 101 11 [1,10,4,0,9,7,0,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step148285 : Forces 13 101 11 [1,0,4,10,9,7,0,6,0,8,3,2] [] Required := by
  refine priced 16 [(2,p 0x192d282241cc20e5122082),(1,p 0x992941120e60e1882)] ?_
  decide +kernel

theorem step148286 : Forces 13 101 11 [1,0,4,0,9,7,10,6,0,8,3,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step148287 : Forces 13 101 11 [1,0,4,0,9,7,0,6,10,8,3,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step86778 : Forces 13 101 10 [1,0,4,0,9,7,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step148283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148284⟩, True.intro⟩, step148285⟩, True.intro⟩, True.intro⟩, step148286⟩, True.intro⟩, step148287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148288 : Forces 13 101 11 [1,0,4,0,0,7,9,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step148289 : Forces 13 101 11 [1,10,4,0,0,7,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step318938 : Forces 13 101 13 [1,0,4,10,0,7,9,6,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step318939 : Forces 13 101 13 [1,12,4,10,0,7,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step318940 : Forces 13 101 13 [1,0,4,10,12,7,9,6,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step318941 : Forces 13 101 13 [1,0,4,10,0,7,9,6,12,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step226026 : Forces 13 101 12 [1,0,4,10,0,7,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step318938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318939⟩, True.intro⟩, True.intro⟩, step318940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148290 : Forces 13 101 11 [1,0,4,10,0,7,9,6,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226026
  decide +kernel

theorem step318942 : Forces 13 101 13 [1,0,4,0,10,7,9,6,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step318943 : Forces 13 101 13 [1,12,4,0,10,7,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step318944 : Forces 13 101 13 [1,0,4,12,10,7,9,6,0,8,3,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step318945 : Forces 13 101 13 [1,0,4,0,10,7,9,6,12,8,3,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step226027 : Forces 13 101 12 [1,0,4,0,10,7,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step318942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step318943⟩, True.intro⟩, step318944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148291 : Forces 13 101 11 [1,0,4,0,10,7,9,6,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step226027
  decide +kernel

theorem step148292 : Forces 13 101 11 [1,0,4,0,0,7,9,6,10,8,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step86779 : Forces 13 101 10 [1,0,4,0,0,7,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step148288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148289⟩, True.intro⟩, step148290⟩, step148291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86780 : Forces 13 101 10 [1,0,4,0,0,7,0,6,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step41979 : Forces 13 101 9 [1,0,4,0,0,7,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step86775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86776⟩, True.intro⟩, step86777⟩, step86778⟩, True.intro⟩, step86779⟩, True.intro⟩, step86780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19053 : Forces 13 101 8 [1,0,4,0,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step41973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41974⟩, True.intro⟩, step41975⟩, step41976⟩, True.intro⟩, step41977⟩, True.intro⟩, step41978⟩, step41979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41980 : Forces 13 101 9 [1,0,4,0,0,0,7,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step41981 : Forces 13 101 9 [1,8,4,0,0,0,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step86781 : Forces 13 101 10 [1,0,4,8,0,0,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step86782 : Forces 13 101 10 [1,9,4,8,0,0,7,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86783 : Forces 13 101 10 [1,0,4,8,9,0,7,6,0,0,3,2] [] Required := by
  refine priced 9999 [(625,p 0x1964c4a0624e4c831441881cc3162882),(208,p 0x653252812938f18c5122082),(625,p 0x32992940f18c5122082)] ?_
  decide +kernel

theorem step148293 : Forces 13 101 11 [1,0,4,8,0,9,7,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step148294 : Forces 13 101 11 [1,10,4,8,0,9,7,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step148295 : Forces 13 101 11 [1,0,4,8,10,9,7,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step148296 : Forces 13 101 11 [1,0,4,8,0,9,7,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148297 : Forces 13 101 11 [1,0,4,8,0,9,7,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86784 : Forces 13 101 10 [1,0,4,8,0,9,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148294⟩, True.intro⟩, True.intro⟩, step148295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148296⟩, step148297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148298 : Forces 13 101 11 [1,0,4,8,0,0,7,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148299 : Forces 13 101 11 [1,10,4,8,0,0,7,6,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148300 : Forces 13 101 11 [1,0,4,8,10,0,7,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step226028 : Forces 13 101 12 [1,0,4,8,0,10,7,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226029 : Forces 13 101 12 [1,11,4,8,0,10,7,6,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step226030 : Forces 13 101 12 [1,0,4,8,11,10,7,6,9,0,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step226031 : Forces 13 101 12 [1,0,4,8,0,10,7,6,9,11,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step148301 : Forces 13 101 11 [1,0,4,8,0,10,7,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step226028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226029⟩, True.intro⟩, True.intro⟩, step226030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148302 : Forces 13 101 11 [1,0,4,8,0,0,7,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86785 : Forces 13 101 10 [1,0,4,8,0,0,7,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step148298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148299⟩, True.intro⟩, True.intro⟩, step148300⟩, step148301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86786 : Forces 13 101 10 [1,0,4,8,0,0,7,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41982 : Forces 13 101 9 [1,0,4,8,0,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86782⟩, True.intro⟩, True.intro⟩, step86783⟩, step86784⟩, True.intro⟩, True.intro⟩, step86785⟩, step86786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86787 : Forces 13 101 10 [1,0,4,0,8,0,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step86788 : Forces 13 101 10 [1,9,4,0,8,0,7,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86789 : Forces 13 101 10 [1,0,4,9,8,0,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step148303 : Forces 13 101 11 [1,0,4,0,8,9,7,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step148304 : Forces 13 101 11 [1,10,4,0,8,9,7,6,0,0,3,2] [] Required := by
  refine priced 10 [(2,p 0xca64a502527162106),(1,p 0x6532528122106),(1,p 0x5532528122106)] ?_
  decide +kernel

theorem step148305 : Forces 13 101 11 [1,0,4,10,8,9,7,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step148306 : Forces 13 101 11 [1,0,4,0,8,9,7,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step148307 : Forces 13 101 11 [1,0,4,0,8,9,7,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86790 : Forces 13 101 10 [1,0,4,0,8,9,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148304⟩, True.intro⟩, step148305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148306⟩, step148307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148308 : Forces 13 101 11 [1,0,4,0,8,0,7,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148309 : Forces 13 101 11 [1,10,4,0,8,0,7,6,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step148310 : Forces 13 101 11 [1,0,4,10,8,0,7,6,9,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step226032 : Forces 13 101 12 [1,0,4,0,8,10,7,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226033 : Forces 13 101 12 [1,11,4,0,8,10,7,6,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step226034 : Forces 13 101 12 [1,0,4,11,8,10,7,6,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step226035 : Forces 13 101 12 [1,0,4,0,8,10,7,6,9,11,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step148311 : Forces 13 101 11 [1,0,4,0,8,10,7,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step226032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226033⟩, True.intro⟩, step226034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148312 : Forces 13 101 11 [1,0,4,0,8,0,7,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step86791 : Forces 13 101 10 [1,0,4,0,8,0,7,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step148308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148309⟩, True.intro⟩, step148310⟩, True.intro⟩, step148311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148313 : Forces 13 101 11 [1,0,4,0,8,0,7,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step148314 : Forces 13 101 11 [1,10,4,0,8,0,7,6,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step148315 : Forces 13 101 11 [1,0,4,10,8,0,7,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step226036 : Forces 13 101 12 [1,0,4,0,8,10,7,6,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step226037 : Forces 13 101 12 [1,11,4,0,8,10,7,6,0,9,3,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step226038 : Forces 13 101 12 [1,0,4,11,8,10,7,6,0,9,3,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step226039 : Forces 13 101 12 [1,0,4,0,8,10,7,6,11,9,3,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step148316 : Forces 13 101 11 [1,0,4,0,8,10,7,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step226036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226037⟩, True.intro⟩, step226038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148317 : Forces 13 101 11 [1,0,4,0,8,0,7,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step86792 : Forces 13 101 10 [1,0,4,0,8,0,7,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step148313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148314⟩, True.intro⟩, step148315⟩, True.intro⟩, step148316⟩, True.intro⟩, True.intro⟩, step148317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41983 : Forces 13 101 9 [1,0,4,0,8,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86788⟩, True.intro⟩, step86789⟩, True.intro⟩, step86790⟩, True.intro⟩, True.intro⟩, step86791⟩, step86792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86793 : Forces 13 101 10 [1,0,4,0,0,8,7,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step86794 : Forces 13 101 10 [1,9,4,0,0,8,7,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step86795 : Forces 13 101 10 [1,0,4,9,0,8,7,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step148318 : Forces 13 101 11 [1,0,4,0,9,8,7,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step148319 : Forces 13 101 11 [1,10,4,0,9,8,7,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step148320 : Forces 13 101 11 [1,0,4,10,9,8,7,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step148321 : Forces 13 101 11 [1,0,4,0,9,8,7,6,10,0,3,2] [] Required := by
  refine priced 10006 [(227,p 0x64c5246290314716a31120831a3082),(228,p 0x326292314818a39120831a3082),(1363,p 0x18a50910830e1882)] ?_
  decide +kernel

theorem step148322 : Forces 13 101 11 [1,0,4,0,9,8,7,6,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step86796 : Forces 13 101 10 [1,0,4,0,9,8,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step148318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148319⟩, True.intro⟩, step148320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148321⟩, step148322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86797 : Forces 13 101 10 [1,0,4,0,0,8,7,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step148323 : Forces 13 101 11 [1,0,4,0,0,8,7,6,0,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step148324 : Forces 13 101 11 [1,10,4,0,0,8,7,6,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step148325 : Forces 13 101 11 [1,0,4,10,0,8,7,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step148326 : Forces 13 101 11 [1,0,4,0,10,8,7,6,0,9,3,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a0624e31261292912083162882),(3,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step148327 : Forces 13 101 11 [1,0,4,0,0,8,7,6,10,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x44f1483162882),(1,p 0x3cd1083122082),(1,p 0xd14840e1882)] ?_
  decide +kernel

theorem step86798 : Forces 13 101 10 [1,0,4,0,0,8,7,6,0,9,3,2] [] Required := by
  refine splitGap ?_ step148323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148324⟩, True.intro⟩, step148325⟩, step148326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41984 : Forces 13 101 9 [1,0,4,0,0,8,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step86793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86794⟩, True.intro⟩, step86795⟩, step86796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86797⟩, step86798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86799 : Forces 13 101 10 [1,0,4,0,0,0,7,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step86800 : Forces 13 101 10 [1,9,4,0,0,0,7,6,8,0,3,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step86801 : Forces 13 101 10 [1,0,4,9,0,0,7,6,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step148328 : Forces 13 101 11 [1,0,4,0,9,0,7,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148329 : Forces 13 101 11 [1,10,4,0,9,0,7,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148330 : Forces 13 101 11 [1,0,4,10,9,0,7,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step226040 : Forces 13 101 12 [1,0,4,0,9,10,7,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450815 : Forces 13 101 19 [1,11,4,0,9,10,7,6,8,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450816 : Forces 13 101 19 [1,11,4,18,9,10,7,6,8,0,3,2] [] Required := by
  refine collision 2 5 5 9 31 ?_
  decide +kernel

theorem step450817 : Forces 13 101 19 [1,11,4,0,9,10,7,6,8,18,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step450317 : Forces 13 101 18 [1,11,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step450815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448395 : Forces 13 101 17 [1,11,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine advance 5 7 ?_ step450317
  decide +kernel

theorem step441575 : Forces 13 101 16 [1,11,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448395
  decide +kernel

theorem step424641 : Forces 13 101 15 [1,11,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine advance 1 3 ?_ step441575
  decide +kernel

theorem step387766 : Forces 13 101 14 [1,11,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine advance 7 9 ?_ step424641
  decide +kernel

theorem step318946 : Forces 13 101 13 [1,11,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine advance 6 8 ?_ step387766
  decide +kernel

theorem step226041 : Forces 13 101 12 [1,11,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step318946
  decide +kernel

theorem step226042 : Forces 13 101 12 [1,0,4,11,9,10,7,6,8,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step226043 : Forces 13 101 12 [1,0,4,0,9,10,7,6,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step148331 : Forces 13 101 11 [1,0,4,0,9,10,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step226040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226041⟩, True.intro⟩, step226042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148332 : Forces 13 101 11 [1,0,4,0,9,0,7,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86802 : Forces 13 101 10 [1,0,4,0,9,0,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148329⟩, True.intro⟩, step148330⟩, True.intro⟩, step148331⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148333 : Forces 13 101 11 [1,0,4,0,0,9,7,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148334 : Forces 13 101 11 [1,10,4,0,0,9,7,6,8,0,3,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step148335 : Forces 13 101 11 [1,0,4,10,0,9,7,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step226044 : Forces 13 101 12 [1,0,4,0,10,9,7,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226045 : Forces 13 101 12 [1,11,4,0,10,9,7,6,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step226046 : Forces 13 101 12 [1,0,4,11,10,9,7,6,8,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step226047 : Forces 13 101 12 [1,0,4,0,10,9,7,6,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step148336 : Forces 13 101 11 [1,0,4,0,10,9,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step226044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226045⟩, True.intro⟩, step226046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148337 : Forces 13 101 11 [1,0,4,0,0,9,7,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step86803 : Forces 13 101 10 [1,0,4,0,0,9,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step148333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148334⟩, True.intro⟩, step148335⟩, step148336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86804 : Forces 13 101 10 [1,0,4,0,0,0,7,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step41985 : Forces 13 101 9 [1,0,4,0,0,0,7,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step86799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86800⟩, True.intro⟩, step86801⟩, step86802⟩, step86803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41986 : Forces 13 101 9 [1,0,4,0,0,0,7,6,0,8,3,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step19054 : Forces 13 101 8 [1,0,4,0,0,0,7,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step41980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41981⟩, True.intro⟩, step41982⟩, step41983⟩, step41984⟩, True.intro⟩, True.intro⟩, step41985⟩, step41986⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
