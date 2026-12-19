import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5381 : Forces 13 101 7 [1,0,5,0,0,2,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step5382 : Forces 13 101 7 [1,6,5,0,0,2,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5383 : Forces 13 101 7 [1,0,5,6,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(15,p 0x65965324e62241481ca31a3082),(122,p 0x6595d324e62239481ca3122082),(638,p 0x6595d324e61e314818a3122082),(106,p 0x6594d320e61e314814a3122082),(304,p 0x6574d120e61e314814a3122082),(107,p 0x32ba6890730f18a4122082),(365,p 0x329a6890730d14a4122082)] ?_
  decide +kernel

theorem step58407 : Forces 13 101 10 [1,0,5,0,6,2,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step58408 : Forces 13 101 10 [1,9,5,0,6,2,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(588,p 0x32cb2992730839478c41862083102),(2353,p 0x174d13c73982108),(1765,p 0x264210)] ?_
  decide +kernel

theorem step58409 : Forces 13 101 10 [1,0,5,9,6,2,0,0,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step58410 : Forces 13 101 10 [1,0,5,0,6,2,9,0,0,0,4,3] [] Required := by
  refine priced 10006 [(455,p 0x32cb24a0e250612828f1c831a3082),(606,p 0x32ca64a0e210610828d14830e1882),(303,p 0x329a6420e14840e1882),(454,p 0x65321080e1882)] ?_
  decide +kernel

theorem step110790 : Forces 13 101 11 [1,0,5,0,6,2,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step266003 : Forces 13 101 13 [1,10,5,0,6,2,0,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step266004 : Forces 13 101 13 [1,10,5,12,6,2,0,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step266005 : Forces 13 101 13 [1,10,5,0,6,2,12,9,0,0,4,3] [] Required := by
  refine priced 10006 [(455,p 0xcb26250292712930949478e41862083102),(1818,p 0x194c94a02908)] ?_
  decide +kernel

theorem step355767 : Forces 13 101 14 [1,10,5,0,6,2,0,9,12,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355768 : Forces 13 101 14 [1,10,5,13,6,2,0,9,12,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step355769 : Forces 13 101 14 [1,10,5,0,6,2,13,9,12,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step407268 : Forces 13 101 15 [1,10,5,0,6,2,0,9,12,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step407269 : Forces 13 101 15 [1,10,5,14,6,2,0,9,12,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step407270 : Forces 13 101 15 [1,10,5,0,6,2,14,9,12,13,4,3] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step355770 : Forces 13 101 14 [1,10,5,0,6,2,0,9,12,13,4,3] [] Required := by
  refine splitGap ?_ step407268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407269⟩, True.intro⟩, True.intro⟩, step407270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266006 : Forces 13 101 13 [1,10,5,0,6,2,0,9,12,0,4,3] [] Required := by
  refine splitGap ?_ step355767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355768⟩, True.intro⟩, True.intro⟩, step355769⟩, True.intro⟩, True.intro⟩, step355770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266007 : Forces 13 101 13 [1,10,5,0,6,2,0,9,0,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177980 : Forces 13 101 12 [1,10,5,0,6,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step266003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266004⟩, True.intro⟩, True.intro⟩, step266005⟩, True.intro⟩, step266006⟩, step266007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110791 : Forces 13 101 11 [1,10,5,0,6,2,0,9,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step177980
  decide +kernel

theorem step110792 : Forces 13 101 11 [1,0,5,10,6,2,0,9,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step110793 : Forces 13 101 11 [1,0,5,0,6,2,10,9,0,0,4,3] [] Required := by
  refine priced 9998 [(381,p 0x1964c4a0524e25261292911c831a3082),(466,p 0x659292812938d14830e1882),(975,p 0xca64a5014840e1882),(212,p 0x25290a1082)] ?_
  decide +kernel

theorem step110794 : Forces 13 101 11 [1,0,5,0,6,2,0,9,10,0,4,3] [] Required := by
  refine priced 9999 [(222,p 0x19314918a41324e612728f18831a3082),(667,p 0x19314918a41324e612728d1883122082),(222,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step110795 : Forces 13 101 11 [1,0,5,0,6,2,0,9,0,10,4,3] [] Required := by
  refine priced 10000 [(217,p 0xc98941324e610728d1883122082),(435,p 0xc96941120e610728d1883122082),(652,p 0xc94941120e610728d18830e1882),(870,p 0x25291e39cc10840e1882)] ?_
  decide +kernel

theorem step58411 : Forces 13 101 10 [1,0,5,0,6,2,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step110790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110791⟩, True.intro⟩, step110792⟩, True.intro⟩, True.intro⟩, step110793⟩, True.intro⟩, step110794⟩, step110795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110796 : Forces 13 101 11 [1,0,5,0,6,2,0,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step266008 : Forces 13 101 13 [1,10,5,0,6,2,0,0,9,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step266009 : Forces 13 101 13 [1,10,5,12,6,2,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step266010 : Forces 13 101 13 [1,10,5,0,6,2,12,0,9,0,4,3] [] Required := by
  refine priced 9998 [(588,p 0xc98a499250712830941478c41862083102),(2353,p 0x16a5084202108)] ?_
  decide +kernel

theorem step355771 : Forces 13 101 14 [1,10,5,0,6,2,0,12,9,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355772 : Forces 13 101 14 [1,10,5,13,6,2,0,12,9,0,4,3] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step355773 : Forces 13 101 14 [1,10,5,0,6,2,13,12,9,0,4,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step407271 : Forces 13 101 15 [1,10,5,0,6,2,0,12,9,13,4,3] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step407272 : Forces 13 101 15 [1,10,5,14,6,2,0,12,9,13,4,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step407273 : Forces 13 101 15 [1,10,5,0,6,2,14,12,9,13,4,3] [] Required := by
  refine collision 6 8 8 11 26 ?_
  decide +kernel

theorem step355774 : Forces 13 101 14 [1,10,5,0,6,2,0,12,9,13,4,3] [] Required := by
  refine splitGap ?_ step407271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407272⟩, True.intro⟩, True.intro⟩, step407273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266011 : Forces 13 101 13 [1,10,5,0,6,2,0,12,9,0,4,3] [] Required := by
  refine splitGap ?_ step355771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355772⟩, True.intro⟩, True.intro⟩, step355773⟩, True.intro⟩, True.intro⟩, step355774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266012 : Forces 13 101 13 [1,10,5,0,6,2,0,0,9,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177981 : Forces 13 101 12 [1,10,5,0,6,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step266008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266009⟩, True.intro⟩, True.intro⟩, step266010⟩, step266011⟩, True.intro⟩, step266012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110797 : Forces 13 101 11 [1,10,5,0,6,2,0,0,9,0,4,3] [] Required := by
  refine advance 0 2 ?_ step177981
  decide +kernel

theorem step110798 : Forces 13 101 11 [1,0,5,10,6,2,0,0,9,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step110799 : Forces 13 101 11 [1,0,5,0,6,2,10,0,9,0,4,3] [] Required := by
  refine priced 10000 [(526,p 0x19314932520e250612828f1c831a3082),(527,p 0x193149264a0e210610828d14830e1882),(526,p 0x629421080e1882)] ?_
  decide +kernel

theorem step110800 : Forces 13 101 11 [1,0,5,0,6,2,0,10,9,0,4,3] [] Required := by
  refine priced 9999 [(222,p 0x19314918a41324e612728f18831a3082),(667,p 0x19314918a41324e612728d1883122082),(222,p 0x19314918a41324e610728d1883122082)] ?_
  decide +kernel

theorem step110801 : Forces 13 101 11 [1,0,5,0,6,2,0,0,9,10,4,3] [] Required := by
  refine priced 5 [(1,p 0x4d120e60e728d14830e1882)] ?_
  decide +kernel

theorem step58412 : Forces 13 101 10 [1,0,5,0,6,2,0,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step110796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110797⟩, True.intro⟩, step110798⟩, True.intro⟩, True.intro⟩, step110799⟩, step110800⟩, True.intro⟩, step110801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58413 : Forces 13 101 10 [1,0,5,0,6,2,0,0,0,9,4,3] [] Required := by
  refine priced 10001 [(1071,p 0x1955120e610728d18830e1882),(715,p 0x174d11ce60e728d14830e1882),(714,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step26834 : Forces 13 101 9 [1,0,5,0,6,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step58407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58408⟩, True.intro⟩, step58409⟩, True.intro⟩, True.intro⟩, step58410⟩, step58411⟩, step58412⟩, step58413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12273 : Forces 13 101 8 [1,0,5,0,6,2,0,0,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step26834
  decide +kernel

theorem step5384 : Forces 13 101 7 [1,0,5,0,6,2,0,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12273
  decide +kernel

theorem step5385 : Forces 13 101 7 [1,0,5,0,0,2,6,0,0,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6594c941c4a0c3cf1883122082),(1,p 0x6594c941c4a0c3cd1483122082),(2,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step26835 : Forces 13 101 9 [1,0,5,0,0,2,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step110802 : Forces 13 101 11 [1,8,5,0,0,2,0,6,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step110803 : Forces 13 101 11 [1,8,5,10,0,2,0,6,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step177982 : Forces 13 101 12 [1,8,5,0,10,2,0,6,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step177983 : Forces 13 101 12 [1,8,5,11,10,2,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step177984 : Forces 13 101 12 [1,8,5,0,10,2,11,6,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step433549 : Forces 13 101 16 [1,8,5,0,10,2,0,6,11,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step433550 : Forces 13 101 16 [1,8,5,15,10,2,0,6,11,0,4,3] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step433551 : Forces 13 101 16 [1,8,5,0,10,2,15,6,11,0,4,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step444968 : Forces 13 101 17 [1,8,5,0,10,2,0,6,11,15,4,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step444969 : Forces 13 101 17 [1,8,5,16,10,2,0,6,11,15,4,3] [] Required := by
  refine collision 2 6 8 12 33 ?_
  decide +kernel

theorem step444970 : Forces 13 101 17 [1,8,5,0,10,2,16,6,11,15,4,3] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step433552 : Forces 13 101 16 [1,8,5,0,10,2,0,6,11,15,4,3] [] Required := by
  refine splitGap ?_ step444968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444969⟩, True.intro⟩, True.intro⟩, step444970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407274 : Forces 13 101 15 [1,8,5,0,10,2,0,6,11,0,4,3] [] Required := by
  refine splitGap ?_ step433549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433550⟩, True.intro⟩, True.intro⟩, step433551⟩, True.intro⟩, True.intro⟩, step433552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355775 : Forces 13 101 14 [1,8,5,0,10,2,0,6,11,0,4,3] [] Required := by
  refine advance 0 3 ?_ step407274
  decide +kernel

theorem step266013 : Forces 13 101 13 [1,8,5,0,10,2,0,6,11,0,4,3] [] Required := by
  refine advance 1 3 ?_ step355775
  decide +kernel

theorem step177985 : Forces 13 101 12 [1,8,5,0,10,2,0,6,11,0,4,3] [] Required := by
  refine advance 4 6 ?_ step266013
  decide +kernel

theorem step177986 : Forces 13 101 12 [1,8,5,0,10,2,0,6,0,11,4,3] [] Required := by
  refine priced 2 [(1,p 0x4a523c73982108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step110804 : Forces 13 101 11 [1,8,5,0,10,2,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step177982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177983⟩, True.intro⟩, True.intro⟩, step177984⟩, True.intro⟩, step177985⟩, step177986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110805 : Forces 13 101 11 [1,8,5,0,0,2,10,6,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step177987 : Forces 13 101 12 [1,8,5,0,0,2,0,6,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step177988 : Forces 13 101 12 [1,8,5,11,0,2,0,6,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step177989 : Forces 13 101 12 [1,8,5,0,11,2,0,6,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step177990 : Forces 13 101 12 [1,8,5,0,0,2,11,6,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step177991 : Forces 13 101 12 [1,8,5,0,0,2,0,6,10,11,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110806 : Forces 13 101 11 [1,8,5,0,0,2,0,6,10,0,4,3] [] Required := by
  refine splitGap ?_ step177987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177988⟩, step177989⟩, True.intro⟩, step177990⟩, True.intro⟩, True.intro⟩, step177991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110807 : Forces 13 101 11 [1,8,5,0,0,2,0,6,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step58414 : Forces 13 101 10 [1,8,5,0,0,2,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step110802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110803⟩, step110804⟩, True.intro⟩, step110805⟩, True.intro⟩, step110806⟩, step110807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26836 : Forces 13 101 9 [1,8,5,0,0,2,0,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step58414
  decide +kernel

theorem step26837 : Forces 13 101 9 [1,0,5,8,0,2,0,6,0,0,4,3] [] Required := by
  refine priced 10002 [(417,p 0x32c98941324e622394818a3122082),(416,p 0x32c94941324e61e314818a3122082),(834,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step58415 : Forces 13 101 10 [1,0,5,0,8,2,0,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step58416 : Forces 13 101 10 [1,9,5,0,8,2,0,6,0,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step58417 : Forces 13 101 10 [1,0,5,9,8,2,0,6,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step58418 : Forces 13 101 10 [1,0,5,0,8,2,9,6,0,0,4,3] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261692932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step58419 : Forces 13 101 10 [1,0,5,0,8,2,0,6,9,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x19314918a41524e612728d18831a3082),(208,p 0x19314918a41524e612728d1883122082),(417,p 0x19314918a41324e612728d1883122082),(1041,p 0xa1082)] ?_
  decide +kernel

theorem step177992 : Forces 13 101 12 [1,0,5,0,8,2,0,6,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step177993 : Forces 13 101 12 [1,11,5,0,8,2,0,6,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step177994 : Forces 13 101 12 [1,0,5,11,8,2,0,6,0,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step177995 : Forces 13 101 12 [1,0,5,0,8,2,11,6,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step177996 : Forces 13 101 12 [1,0,5,0,8,2,0,6,11,9,4,3] [] Required := by
  refine priced 10003 [(357,p 0x1320e610728d1883162882),(1072,p 0x1320e610728d18830e1882)] ?_
  decide +kernel

theorem step110808 : Forces 13 101 11 [1,0,5,0,8,2,0,6,0,9,4,3] [] Required := by
  refine splitGap ?_ step177992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step177993⟩, True.intro⟩, step177994⟩, True.intro⟩, True.intro⟩, step177995⟩, True.intro⟩, step177996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58420 : Forces 13 101 10 [1,0,5,0,8,2,0,6,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step110808
  decide +kernel

theorem step26838 : Forces 13 101 9 [1,0,5,0,8,2,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step58415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58416⟩, True.intro⟩, step58417⟩, True.intro⟩, True.intro⟩, step58418⟩, True.intro⟩, step58419⟩, step58420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26839 : Forces 13 101 9 [1,0,5,0,0,2,8,6,0,0,4,3] [] Required := by
  refine priced 80 [(4,p 0x32c98940c49c624c4d120831a3082),(1,p 0x32a92940949c4a4c3491083122082),(1,p 0xca64a5034910830e1882),(4,p 0x324a5234910830e1882),(1,p 0xa92948910830e1882)] ?_
  decide +kernel

theorem step26840 : Forces 13 101 9 [1,0,5,0,0,2,0,6,8,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d1883122082),(1,p 0x32629229482649cc44d1883122082)] ?_
  decide +kernel

theorem step58421 : Forces 13 101 10 [1,0,5,0,0,2,0,6,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step58422 : Forces 13 101 10 [1,9,5,0,0,2,0,6,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step58423 : Forces 13 101 10 [1,0,5,9,0,2,0,6,0,8,4,3] [] Required := by
  refine priced 10002 [(86,p 0xc98941324e622394818a3122082),(431,p 0xc98941324e61e314818a3122082),(690,p 0xc94941120e61e314818a3122082),(690,p 0x25292241cc18a50e1882)] ?_
  decide +kernel

theorem step58424 : Forces 13 101 10 [1,0,5,0,9,2,0,6,0,8,4,3] [] Required := by
  refine priced 10002 [(455,p 0xc98941324e610728d1883122082),(519,p 0xc96941120e610728d1883122082),(390,p 0xa92941120e60e728d10830e1882),(649,p 0x25291e39cc10840e1882)] ?_
  decide +kernel

theorem step58425 : Forces 13 101 10 [1,0,5,0,0,2,9,6,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step58426 : Forces 13 101 10 [1,0,5,0,0,2,0,6,9,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step26841 : Forces 13 101 9 [1,0,5,0,0,2,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step58421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58422⟩, True.intro⟩, step58423⟩, step58424⟩, True.intro⟩, step58425⟩, True.intro⟩, step58426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12274 : Forces 13 101 8 [1,0,5,0,0,2,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step26835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26836⟩, True.intro⟩, step26837⟩, step26838⟩, True.intro⟩, step26839⟩, True.intro⟩, step26840⟩, step26841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5386 : Forces 13 101 7 [1,0,5,0,0,2,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12274
  decide +kernel

theorem step26842 : Forces 13 101 9 [1,0,5,0,0,2,0,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step110809 : Forces 13 101 11 [1,8,5,0,0,2,0,0,6,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step110810 : Forces 13 101 11 [1,8,5,10,0,2,0,0,6,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step177997 : Forces 13 101 12 [1,8,5,0,10,2,0,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step177998 : Forces 13 101 12 [1,8,5,11,10,2,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step177999 : Forces 13 101 12 [1,8,5,0,10,2,11,0,6,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step433553 : Forces 13 101 16 [1,8,5,0,10,2,0,11,6,0,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step433554 : Forces 13 101 16 [1,8,5,15,10,2,0,11,6,0,4,3] [] Required := by
  refine priced 10002 [(441,p 0xc98a48c520992730939439c8),(147,p 0x64c52462904c939839ca),(687,p 0x3262924c839839ca),(49,p 0x3262923c739839ca),(147,p 0x1529491e39cc)] ?_
  decide +kernel

theorem step433555 : Forces 13 101 16 [1,8,5,0,10,2,15,11,6,0,4,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step444971 : Forces 13 101 17 [1,8,5,0,10,2,0,11,6,15,4,3] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step444972 : Forces 13 101 17 [1,8,5,16,10,2,0,11,6,15,4,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step444973 : Forces 13 101 17 [1,8,5,0,10,2,16,11,6,15,4,3] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step433556 : Forces 13 101 16 [1,8,5,0,10,2,0,11,6,15,4,3] [] Required := by
  refine splitGap ?_ step444971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444972⟩, True.intro⟩, True.intro⟩, step444973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407275 : Forces 13 101 15 [1,8,5,0,10,2,0,11,6,0,4,3] [] Required := by
  refine splitGap ?_ step433553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433554⟩, True.intro⟩, True.intro⟩, step433555⟩, True.intro⟩, True.intro⟩, step433556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step355776 : Forces 13 101 14 [1,8,5,0,10,2,0,11,6,0,4,3] [] Required := by
  refine advance 0 3 ?_ step407275
  decide +kernel

theorem step266014 : Forces 13 101 13 [1,8,5,0,10,2,0,11,6,0,4,3] [] Required := by
  refine advance 1 3 ?_ step355776
  decide +kernel

theorem step178000 : Forces 13 101 12 [1,8,5,0,10,2,0,11,6,0,4,3] [] Required := by
  refine advance 4 6 ?_ step266014
  decide +kernel

theorem step178001 : Forces 13 101 12 [1,8,5,0,10,2,0,0,6,11,4,3] [] Required := by
  refine priced 16 [(1,p 0x32992730939478c41862083102),(3,p 0x113c73982108),(2,p 0x4210)] ?_
  decide +kernel

theorem step110811 : Forces 13 101 11 [1,8,5,0,10,2,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step177997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177998⟩, True.intro⟩, True.intro⟩, step177999⟩, step178000⟩, True.intro⟩, step178001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178002 : Forces 13 101 12 [1,8,5,0,0,2,10,0,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step178003 : Forces 13 101 12 [1,8,5,11,0,2,10,0,6,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step178004 : Forces 13 101 12 [1,8,5,0,11,2,10,0,6,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step178005 : Forces 13 101 12 [1,8,5,0,0,2,10,11,6,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1931491e68841842082102),(1428,p 0x294a1a2108)] ?_
  decide +kernel

theorem step178006 : Forces 13 101 12 [1,8,5,0,0,2,10,0,6,11,4,3] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step110812 : Forces 13 101 11 [1,8,5,0,0,2,10,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step178002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178003⟩, step178004⟩, True.intro⟩, True.intro⟩, step178005⟩, True.intro⟩, step178006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178007 : Forces 13 101 12 [1,8,5,0,0,2,0,10,6,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step178008 : Forces 13 101 12 [1,8,5,11,0,2,0,10,6,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step178009 : Forces 13 101 12 [1,8,5,0,11,2,0,10,6,0,4,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step178010 : Forces 13 101 12 [1,8,5,0,0,2,11,10,6,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step178011 : Forces 13 101 12 [1,8,5,0,0,2,0,10,6,11,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110813 : Forces 13 101 11 [1,8,5,0,0,2,0,10,6,0,4,3] [] Required := by
  refine splitGap ?_ step178007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178008⟩, step178009⟩, True.intro⟩, step178010⟩, True.intro⟩, True.intro⟩, step178011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110814 : Forces 13 101 11 [1,8,5,0,0,2,0,0,6,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step58427 : Forces 13 101 10 [1,8,5,0,0,2,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step110809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110810⟩, step110811⟩, True.intro⟩, step110812⟩, step110813⟩, True.intro⟩, step110814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26843 : Forces 13 101 9 [1,8,5,0,0,2,0,0,6,0,4,3] [] Required := by
  refine advance 0 2 ?_ step58427
  decide +kernel

theorem step26844 : Forces 13 101 9 [1,0,5,8,0,2,0,0,6,0,4,3] [] Required := by
  refine priced 10000 [(108,p 0x32629265324e61e394818a31a3082),(322,p 0x3262925d324e61e394818a3122082),(215,p 0x3262925d324e61e314818a3122082),(323,p 0x3262924d324e61e314818a3122082),(107,p 0x3262924d324e61a314818a3122082),(430,p 0x192d4926990730d18a4122082)] ?_
  decide +kernel

theorem step58428 : Forces 13 101 10 [1,0,5,0,8,2,0,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step58429 : Forces 13 101 10 [1,9,5,0,8,2,0,0,6,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step58430 : Forces 13 101 10 [1,0,5,9,8,2,0,0,6,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step58431 : Forces 13 101 10 [1,0,5,0,8,2,9,0,6,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x1931492a4a0e250610828f1883122082),(625,p 0xc98a493210710830d10830e1882),(417,p 0x529421080a1082),(417,p 0x21080a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step58432 : Forces 13 101 10 [1,0,5,0,8,2,0,9,6,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x19314918a41524e612728d18831a3082),(208,p 0x19314918a41524e612728d1883122082),(417,p 0x19314918a41324e612728d1883122082),(1041,p 0xa1082)] ?_
  decide +kernel

theorem step58433 : Forces 13 101 10 [1,0,5,0,8,2,0,0,6,9,4,3] [] Required := by
  refine priced 10001 [(1071,p 0x55120e610728d18830e1882),(715,p 0x4d11ce60e728d14830e1882),(714,p 0x111ce70e1882)] ?_
  decide +kernel

theorem step26845 : Forces 13 101 9 [1,0,5,0,8,2,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step58428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58429⟩, True.intro⟩, step58430⟩, True.intro⟩, True.intro⟩, step58431⟩, step58432⟩, True.intro⟩, step58433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58434 : Forces 13 101 10 [1,0,5,0,0,2,8,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step58435 : Forces 13 101 10 [1,9,5,0,0,2,8,0,6,0,4,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step58436 : Forces 13 101 10 [1,0,5,9,0,2,8,0,6,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step58437 : Forces 13 101 10 [1,0,5,0,9,2,8,0,6,0,4,3] [] Required := by
  refine priced 9998 [(833,p 0x1931492a4a0e250610828f1883122082),(625,p 0xc98a493210710830d10830e1882),(417,p 0x529421080a1082),(417,p 0x21080a1082),(416,p 0xa1082)] ?_
  decide +kernel

theorem step58438 : Forces 13 101 10 [1,0,5,0,0,2,8,9,6,0,4,3] [] Required := by
  refine priced 10005 [(143,p 0x19314918a40c51c628c65320831e3882),(143,p 0x19314918a40c51c628c5511c831a3082),(857,p 0x3262923cd1083122082)] ?_
  decide +kernel

theorem step58439 : Forces 13 101 10 [1,0,5,0,0,2,8,0,6,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step26846 : Forces 13 101 9 [1,0,5,0,0,2,8,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step58434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58435⟩, True.intro⟩, step58436⟩, step58437⟩, True.intro⟩, True.intro⟩, step58438⟩, True.intro⟩, step58439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26847 : Forces 13 101 9 [1,0,5,0,0,2,0,8,6,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d1883122082),(1,p 0x32629229482649cc44d1883122082)] ?_
  decide +kernel

theorem step26848 : Forces 13 101 9 [1,0,5,0,0,2,0,0,6,8,4,3] [] Required := by
  refine priced 10004 [(91,p 0xcb261cc5d11c831a3082),(35,p 0xcb261cc44d1883122082),(463,p 0xba641cc3cd1883122082),(71,p 0x9a641cc3cd1083122082),(463,p 0x9a241cc3cd1083122082),(725,p 0x2688e730d14840e1882)] ?_
  decide +kernel

theorem step12275 : Forces 13 101 8 [1,0,5,0,0,2,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step26842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26843⟩, True.intro⟩, step26844⟩, step26845⟩, True.intro⟩, step26846⟩, step26847⟩, True.intro⟩, step26848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5387 : Forces 13 101 7 [1,0,5,0,0,2,0,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12275
  decide +kernel

theorem step5388 : Forces 13 101 7 [1,0,5,0,0,2,0,0,0,6,4,3] [] Required := by
  refine priced 10000 [(455,p 0x32ca641cc44d1883122082),(227,p 0x32ba241cc44d1883122082),(227,p 0x32aa241cc3cd1883122082),(227,p 0x329a241cc3cd10830e1882),(455,p 0x2a8a241cc34910830e1882),(454,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step2008 : Forces 13 101 6 [1,0,5,0,0,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step5381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5382⟩, True.intro⟩, step5383⟩, step5384⟩, True.intro⟩, step5385⟩, step5386⟩, step5387⟩, step5388⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
