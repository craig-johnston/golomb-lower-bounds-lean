import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6849 : Forces 13 101 7 [1,0,3,0,4,5,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f1483162882),(1,p 0x196594d320e60e728d1083122082),(1,p 0x32ca69a239cc14840e1882)] ?_
  decide +kernel

theorem step6850 : Forces 13 101 7 [1,6,3,0,4,5,0,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 9 ?_
  decide +kernel

theorem step6851 : Forces 13 101 7 [1,0,3,6,4,5,0,0,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 9 ?_
  decide +kernel

theorem step6852 : Forces 13 101 7 [1,0,3,0,4,5,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step14769 : Forces 13 101 8 [1,0,3,0,4,5,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step14770 : Forces 13 101 8 [1,7,3,0,4,5,0,6,0,0,0,2] [] Required := by
  refine priced 10002 [(208,p 0x65964c4a0a92730839468c41862083102),(417,p 0x65964a4a0a90730839468a41852082902),(417,p 0x6595ca4a0990730839468a41852082902),(1875,p 0x195494a439ce),(208,p 0x5294)] ?_
  decide +kernel

theorem step14771 : Forces 13 101 8 [1,0,3,7,4,5,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step14772 : Forces 13 101 8 [1,0,3,0,4,5,7,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step14773 : Forces 13 101 8 [1,0,3,0,4,5,0,6,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step33680 : Forces 13 101 9 [1,0,3,0,4,5,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33681 : Forces 13 101 9 [1,8,3,0,4,5,0,6,0,7,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step33682 : Forces 13 101 9 [1,0,3,8,4,5,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33683 : Forces 13 101 9 [1,0,3,0,4,5,8,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33684 : Forces 13 101 9 [1,0,3,0,4,5,0,6,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step208843 : Forces 13 101 12 [1,0,3,0,4,5,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step208844 : Forces 13 101 12 [1,11,3,0,4,5,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step208845 : Forces 13 101 12 [1,0,3,11,4,5,0,6,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step208846 : Forces 13 101 12 [1,0,3,0,4,5,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step208847 : Forces 13 101 12 [1,0,3,0,4,5,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132322 : Forces 13 101 11 [1,0,3,0,4,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step208843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208844⟩, True.intro⟩, step208845⟩, True.intro⟩, True.intro⟩, step208846⟩, True.intro⟩, step208847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72705 : Forces 13 101 10 [1,0,3,0,4,5,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step132322
  decide +kernel

theorem step33685 : Forces 13 101 9 [1,0,3,0,4,5,0,6,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step72705
  decide +kernel

theorem step14774 : Forces 13 101 8 [1,0,3,0,4,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step33680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33681⟩, True.intro⟩, step33682⟩, True.intro⟩, True.intro⟩, step33683⟩, True.intro⟩, step33684⟩, True.intro⟩, step33685⟩, True.intro⟩
  decide +kernel

theorem step14775 : Forces 13 101 8 [1,0,3,0,4,5,0,6,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step6853 : Forces 13 101 7 [1,0,3,0,4,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step14769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14770⟩, True.intro⟩, step14771⟩, True.intro⟩, True.intro⟩, step14772⟩, True.intro⟩, step14773⟩, step14774⟩, step14775⟩, True.intro⟩
  decide +kernel

theorem step14776 : Forces 13 101 8 [1,0,3,0,4,5,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step14777 : Forces 13 101 8 [1,7,3,0,4,5,0,0,6,0,0,2] [] Required := by
  refine priced 10004 [(30,p 0x659314932a92730839478c41862083102),(59,p 0x659314932a92730839468c41852082902),(447,p 0x65931492aa92730839468c41852082902),(59,p 0x65931492aa92730839468a41852082902),(447,p 0x65931492a990730739468a41852082902),(1785,p 0x19294a2239ce),(149,p 0xa52839ce)] ?_
  decide +kernel

theorem step14778 : Forces 13 101 8 [1,0,3,7,4,5,0,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step14779 : Forces 13 101 8 [1,0,3,0,4,5,7,0,6,0,0,2] [] Required := by
  refine priced 5001 [(274,p 0x659314932620e290614828f1c831e3882),(21,p 0x659314932520e250612828f1c831e3882),(56,p 0x659314910840d14830e1882),(309,p 0xcaa529221080e1882)] ?_
  decide +kernel

theorem step14780 : Forces 13 101 8 [1,0,3,0,4,5,0,7,6,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step14781 : Forces 13 101 8 [1,0,3,0,4,5,0,0,6,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step14782 : Forces 13 101 8 [1,0,3,0,4,5,0,0,6,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step6854 : Forces 13 101 7 [1,0,3,0,4,5,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step14776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14777⟩, True.intro⟩, step14778⟩, True.intro⟩, True.intro⟩, step14779⟩, step14780⟩, True.intro⟩, step14781⟩, step14782⟩, True.intro⟩
  decide +kernel

theorem step14783 : Forces 13 101 8 [1,0,3,0,4,5,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step14784 : Forces 13 101 8 [1,7,3,0,4,5,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(455,p 0x64c5a8caa992730839468c41862083102),(454,p 0x64c5a8ba6890730739468c41852082902),(455,p 0xc5ac9a239ce),(3636,p 0xb5ac9a239ce),(455,p 0x2d6b264210)] ?_
  decide +kernel

theorem step14785 : Forces 13 101 8 [1,0,3,7,4,5,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step14786 : Forces 13 101 8 [1,0,3,0,4,5,7,0,0,6,0,2] [] Required := by
  refine priced 10003 [(50,p 0x64c5a8cb25a0e290610828f1c831a3082),(273,p 0x64c5a8cb2520e290610828f1c831a3082),(50,p 0x64c5a8cb2520e250610828d1883162882),(249,p 0x64c5a8cb2520e250610828d1883122082),(50,p 0x3262d4659290710830b1483122082),(149,p 0x19316a2a990838b14830e1882),(149,p 0x19316a2a890838b14830e1882),(149,p 0x19316a2a890838b10830e1882),(448,p 0x19316a2a890838910830e1882),(100,p 0x64c5a8aa2420e10840e1882),(49,p 0x64c5a89a2420e10840e1882),(100,p 0xc98b51321080e1882)] ?_
  decide +kernel

theorem step33686 : Forces 13 101 9 [1,0,3,0,4,5,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33687 : Forces 13 101 9 [1,8,3,0,4,5,0,7,0,6,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step33688 : Forces 13 101 9 [1,0,3,8,4,5,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33689 : Forces 13 101 9 [1,0,3,0,4,5,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33690 : Forces 13 101 9 [1,0,3,0,4,5,0,7,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step33691 : Forces 13 101 9 [1,0,3,0,4,5,0,7,0,6,8,2] [] Required := by
  refine priced 9997 [(312,p 0xc98941320e610728d1883162882),(938,p 0xc94941120e610728d18830e1882),(312,p 0xa92941120e60e728b14830e1882),(625,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step14787 : Forces 13 101 8 [1,0,3,0,4,5,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step33686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33687⟩, True.intro⟩, step33688⟩, True.intro⟩, True.intro⟩, step33689⟩, True.intro⟩, step33690⟩, True.intro⟩, step33691⟩, True.intro⟩
  decide +kernel

theorem step14788 : Forces 13 101 8 [1,0,3,0,4,5,0,0,7,6,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step14789 : Forces 13 101 8 [1,0,3,0,4,5,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step6855 : Forces 13 101 7 [1,0,3,0,4,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14784⟩, True.intro⟩, step14785⟩, True.intro⟩, True.intro⟩, step14786⟩, step14787⟩, step14788⟩, True.intro⟩, step14789⟩, True.intro⟩
  decide +kernel

theorem step14790 : Forces 13 101 8 [1,0,3,0,4,5,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step14791 : Forces 13 101 8 [1,7,3,0,4,5,0,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14792 : Forces 13 101 8 [1,0,3,7,4,5,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step14793 : Forces 13 101 8 [1,0,3,0,4,5,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(385,p 0x32cb2520e250612828f1c831a3082),(384,p 0x32caa4a0e210610828d18830e1882),(769,p 0xcaa990838b10830e1882),(385,p 0x55321080e1882)] ?_
  decide +kernel

theorem step132323 : Forces 13 101 11 [1,0,3,0,4,5,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step132324 : Forces 13 101 11 [1,10,3,0,4,5,0,7,0,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1964c4a0992730839478e41862083102),(2857,p 0x5494a439ce)] ?_
  decide +kernel

theorem step132325 : Forces 13 101 11 [1,0,3,10,4,5,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step132326 : Forces 13 101 11 [1,0,3,0,4,5,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(208,p 0x1964c4a0624e312618929120831a3082),(268,p 0x1964c4a0524e252612929120831a3082),(1191,p 0xca64a5014840e1882),(238,p 0x25290a1082)] ?_
  decide +kernel

theorem step132327 : Forces 13 101 11 [1,0,3,0,4,5,0,7,10,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step208848 : Forces 13 101 12 [1,0,3,0,4,5,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step375952 : Forces 13 101 14 [1,11,3,0,4,5,0,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step375953 : Forces 13 101 14 [1,11,3,13,4,5,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step375954 : Forces 13 101 14 [1,11,3,0,4,5,13,7,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step375955 : Forces 13 101 14 [1,11,3,0,4,5,0,7,13,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x992730839468c41852082902),(2,p 0x39ce)] ?_
  decide +kernel

theorem step301340 : Forces 13 101 13 [1,11,3,0,4,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step375952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step375953⟩, True.intro⟩, True.intro⟩, step375954⟩, True.intro⟩, step375955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208849 : Forces 13 101 12 [1,11,3,0,4,5,0,7,0,10,6,2] [] Required := by
  refine advance 0 2 ?_ step301340
  decide +kernel

theorem step208850 : Forces 13 101 12 [1,0,3,11,4,5,0,7,0,10,6,2] [] Required := by
  refine collision 2 5 9 12 18 ?_
  decide +kernel

theorem step208851 : Forces 13 101 12 [1,0,3,0,4,5,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step208852 : Forces 13 101 12 [1,0,3,0,4,5,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step132328 : Forces 13 101 11 [1,0,3,0,4,5,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step208848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208849⟩, True.intro⟩, step208850⟩, True.intro⟩, True.intro⟩, step208851⟩, True.intro⟩, step208852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72706 : Forces 13 101 10 [1,0,3,0,4,5,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step132323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132324⟩, True.intro⟩, step132325⟩, True.intro⟩, True.intro⟩, step132326⟩, True.intro⟩, step132327⟩, step132328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33692 : Forces 13 101 9 [1,0,3,0,4,5,0,7,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step72706
  decide +kernel

theorem step14794 : Forces 13 101 8 [1,0,3,0,4,5,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33692
  decide +kernel

theorem step132329 : Forces 13 101 11 [1,0,3,0,4,5,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step132330 : Forces 13 101 11 [1,10,3,0,4,5,0,0,7,0,6,2] [] Required := by
  refine priced 10003 [(577,p 0x19314932a92730939478e41862083102),(385,p 0x64c5249a239cc1ce51a2906),(1538,p 0x294a2239ce),(385,p 0xa5284210)] ?_
  decide +kernel

theorem step132331 : Forces 13 101 11 [1,0,3,10,4,5,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step208853 : Forces 13 101 12 [1,0,3,0,4,5,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step208854 : Forces 13 101 12 [1,11,3,0,4,5,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step208855 : Forces 13 101 12 [1,0,3,11,4,5,10,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step208856 : Forces 13 101 12 [1,0,3,0,4,5,10,11,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x326292314814a38f1c831a3082),(833,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step208857 : Forces 13 101 12 [1,0,3,0,4,5,10,0,7,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step132332 : Forces 13 101 11 [1,0,3,0,4,5,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step208853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208854⟩, True.intro⟩, step208855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208856⟩, True.intro⟩, step208857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132333 : Forces 13 101 11 [1,0,3,0,4,5,0,10,7,0,6,2] [] Required := by
  refine priced 40 [(4,p 0x19314918a41324e612728d1883162882),(1,p 0x1929492239cc1ce50e1882)] ?_
  decide +kernel

theorem step132334 : Forces 13 101 11 [1,0,3,0,4,5,0,0,7,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x5511ce60e728b14830e1882)] ?_
  decide +kernel

theorem step72707 : Forces 13 101 10 [1,0,3,0,4,5,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step132329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132330⟩, True.intro⟩, step132331⟩, True.intro⟩, True.intro⟩, step132332⟩, step132333⟩, True.intro⟩, step132334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33693 : Forces 13 101 9 [1,0,3,0,4,5,0,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step72707
  decide +kernel

theorem step14795 : Forces 13 101 8 [1,0,3,0,4,5,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33693
  decide +kernel

theorem step14796 : Forces 13 101 8 [1,0,3,0,4,5,0,0,0,7,6,2] [] Required := by
  refine priced 40 [(1,p 0x1965320e610728d1883162882),(3,p 0x1955120e610728d18830e1882),(2,p 0x194d120e610728d18830e1882),(3,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step6856 : Forces 13 101 7 [1,0,3,0,4,5,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step14790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14791⟩, True.intro⟩, step14792⟩, True.intro⟩, True.intro⟩, step14793⟩, step14794⟩, step14795⟩, step14796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2800 : Forces 13 101 6 [1,0,3,0,4,5,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6850⟩, True.intro⟩, step6851⟩, True.intro⟩, True.intro⟩, step6852⟩, step6853⟩, step6854⟩, step6855⟩, step6856⟩, True.intro⟩
  decide +kernel

end Pure13L101
