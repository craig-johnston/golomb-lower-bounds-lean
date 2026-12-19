import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6898 : Forces 13 101 7 [1,0,3,0,5,4,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f1483162882),(1,p 0x196594d320e60e728d1083122082),(1,p 0x32ca69a239cc14840e1882)] ?_
  decide +kernel

theorem step6899 : Forces 13 101 7 [1,6,3,0,5,4,0,0,0,0,0,2] [] Required := by
  refine collision 1 3 4 6 9 ?_
  decide +kernel

theorem step6900 : Forces 13 101 7 [1,0,3,6,5,4,0,0,0,0,0,2] [] Required := by
  refine collision 2 4 4 6 9 ?_
  decide +kernel

theorem step6901 : Forces 13 101 7 [1,0,3,0,5,4,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step14915 : Forces 13 101 8 [1,0,3,0,5,4,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step14916 : Forces 13 101 8 [1,7,3,0,5,4,0,6,0,0,0,2] [] Required := by
  refine priced 10002 [(208,p 0x65964c4a0a92730839468c41862083102),(417,p 0x65964a4a0a90730839468a41852082902),(417,p 0x6595ca4a0990730839468a41852082902),(1875,p 0x195494a439ce),(208,p 0x5294)] ?_
  decide +kernel

theorem step14917 : Forces 13 101 8 [1,0,3,7,5,4,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step14918 : Forces 13 101 8 [1,0,3,0,5,4,7,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step14919 : Forces 13 101 8 [1,0,3,0,5,4,0,6,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step33865 : Forces 13 101 9 [1,0,3,0,5,4,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33866 : Forces 13 101 9 [1,8,3,0,5,4,0,6,0,7,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step33867 : Forces 13 101 9 [1,0,3,8,5,4,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33868 : Forces 13 101 9 [1,0,3,0,5,4,8,6,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33869 : Forces 13 101 9 [1,0,3,0,5,4,0,6,8,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step208947 : Forces 13 101 12 [1,0,3,0,5,4,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step208948 : Forces 13 101 12 [1,11,3,0,5,4,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step208949 : Forces 13 101 12 [1,0,3,11,5,4,0,6,0,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step208950 : Forces 13 101 12 [1,0,3,0,5,4,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step208951 : Forces 13 101 12 [1,0,3,0,5,4,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step132507 : Forces 13 101 11 [1,0,3,0,5,4,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step208947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208948⟩, True.intro⟩, step208949⟩, True.intro⟩, True.intro⟩, step208950⟩, True.intro⟩, step208951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72929 : Forces 13 101 10 [1,0,3,0,5,4,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step132507
  decide +kernel

theorem step33870 : Forces 13 101 9 [1,0,3,0,5,4,0,6,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step72929
  decide +kernel

theorem step14920 : Forces 13 101 8 [1,0,3,0,5,4,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step33865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33866⟩, True.intro⟩, step33867⟩, True.intro⟩, True.intro⟩, step33868⟩, True.intro⟩, step33869⟩, True.intro⟩, step33870⟩, True.intro⟩
  decide +kernel

theorem step14921 : Forces 13 101 8 [1,0,3,0,5,4,0,6,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step6902 : Forces 13 101 7 [1,0,3,0,5,4,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step14915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14916⟩, True.intro⟩, step14917⟩, True.intro⟩, True.intro⟩, step14918⟩, True.intro⟩, step14919⟩, step14920⟩, step14921⟩, True.intro⟩
  decide +kernel

theorem step14922 : Forces 13 101 8 [1,0,3,0,5,4,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step14923 : Forces 13 101 8 [1,7,3,0,5,4,0,0,6,0,0,2] [] Required := by
  refine priced 10004 [(30,p 0x659314932a92730839478c41862083102),(59,p 0x659314932a92730839468c41852082902),(447,p 0x65931492aa92730839468c41852082902),(59,p 0x65931492aa92730839468a41852082902),(447,p 0x65931492a990730739468a41852082902),(1785,p 0x19294a2239ce),(149,p 0xa52839ce)] ?_
  decide +kernel

theorem step14924 : Forces 13 101 8 [1,0,3,7,5,4,0,0,6,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step14925 : Forces 13 101 8 [1,0,3,0,5,4,7,0,6,0,0,2] [] Required := by
  refine priced 10001 [(429,p 0x659314932620e290614828f1c831a3082),(285,p 0x65931492e520e250612828f1c831a3082),(715,p 0x65529490e1882)] ?_
  decide +kernel

theorem step14926 : Forces 13 101 8 [1,0,3,0,5,4,0,7,6,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step14927 : Forces 13 101 8 [1,0,3,0,5,4,0,0,6,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step14928 : Forces 13 101 8 [1,0,3,0,5,4,0,0,6,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step6903 : Forces 13 101 7 [1,0,3,0,5,4,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step14922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14923⟩, True.intro⟩, step14924⟩, True.intro⟩, True.intro⟩, step14925⟩, step14926⟩, True.intro⟩, step14927⟩, step14928⟩, True.intro⟩
  decide +kernel

theorem step14929 : Forces 13 101 8 [1,0,3,0,5,4,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step14930 : Forces 13 101 8 [1,7,3,0,5,4,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(455,p 0x64c5a8caa992730839468c41862083102),(454,p 0x64c5a8ba6890730739468c41852082902),(455,p 0xc5ac9a239ce),(3636,p 0xb5ac9a239ce),(455,p 0x2d6b264210)] ?_
  decide +kernel

theorem step14931 : Forces 13 101 8 [1,0,3,7,5,4,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step14932 : Forces 13 101 8 [1,0,3,0,5,4,7,0,0,6,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step33871 : Forces 13 101 9 [1,0,3,0,5,4,0,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33872 : Forces 13 101 9 [1,8,3,0,5,4,0,7,0,6,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step33873 : Forces 13 101 9 [1,0,3,8,5,4,0,7,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33874 : Forces 13 101 9 [1,0,3,0,5,4,8,7,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33875 : Forces 13 101 9 [1,0,3,0,5,4,0,7,8,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step33876 : Forces 13 101 9 [1,0,3,0,5,4,0,7,0,6,8,2] [] Required := by
  refine priced 10002 [(385,p 0xc94941120e610728d1883122082),(1153,p 0xc94941120e610728d18830e1882),(770,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step14933 : Forces 13 101 8 [1,0,3,0,5,4,0,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step33871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33872⟩, True.intro⟩, step33873⟩, True.intro⟩, True.intro⟩, step33874⟩, True.intro⟩, step33875⟩, True.intro⟩, step33876⟩, True.intro⟩
  decide +kernel

theorem step14934 : Forces 13 101 8 [1,0,3,0,5,4,0,0,7,6,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step14935 : Forces 13 101 8 [1,0,3,0,5,4,0,0,0,6,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step6904 : Forces 13 101 7 [1,0,3,0,5,4,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14930⟩, True.intro⟩, step14931⟩, True.intro⟩, True.intro⟩, step14932⟩, step14933⟩, step14934⟩, True.intro⟩, step14935⟩, True.intro⟩
  decide +kernel

theorem step14936 : Forces 13 101 8 [1,0,3,0,5,4,0,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step14937 : Forces 13 101 8 [1,7,3,0,5,4,0,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14938 : Forces 13 101 8 [1,0,3,7,5,4,0,0,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step14939 : Forces 13 101 8 [1,0,3,0,5,4,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step132508 : Forces 13 101 11 [1,0,3,0,5,4,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step132509 : Forces 13 101 11 [1,10,3,0,5,4,0,7,0,0,6,2] [] Required := by
  refine priced 9997 [(714,p 0x1964c4a0992730839478e41862083102),(2857,p 0x5494a439ce)] ?_
  decide +kernel

theorem step132510 : Forces 13 101 11 [1,0,3,10,5,4,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step132511 : Forces 13 101 11 [1,0,3,0,5,4,10,7,0,0,6,2] [] Required := by
  refine priced 10000 [(208,p 0x1964c4a0624e312618929120831a3082),(268,p 0x1964c4a0524e252612929120831a3082),(1191,p 0xca64a5014840e1882),(238,p 0x25290a1082)] ?_
  decide +kernel

theorem step132512 : Forces 13 101 11 [1,0,3,0,5,4,0,7,10,0,6,2] [] Required := by
  refine priced 5000 [(86,p 0x19314918a41524e612728d1883162882),(345,p 0x19314918a41324e612728d1883162882),(86,p 0x19314918a41324e612728d1883122082),(259,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step208952 : Forces 13 101 12 [1,0,3,0,5,4,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step376014 : Forces 13 101 14 [1,11,3,0,5,4,0,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step376015 : Forces 13 101 14 [1,11,3,13,5,4,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step376016 : Forces 13 101 14 [1,11,3,0,5,4,13,7,0,10,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x132528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step449785 : Forces 13 101 18 [1,11,3,0,5,4,0,7,13,10,6,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449786 : Forces 13 101 18 [1,11,3,17,5,4,0,7,13,10,6,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step450924 : Forces 13 101 20 [1,11,3,0,5,4,17,7,13,10,6,2] [19] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450925 : Forces 13 101 20 [1,11,3,19,5,4,17,7,13,10,6,2] [] Required := by
  refine collision 2 6 8 12 31 ?_
  decide +kernel

theorem step450649 : Forces 13 101 19 [1,11,3,0,5,4,17,7,13,10,6,2] [] Required := by
  refine splitGap ?_ step450924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449787 : Forces 13 101 18 [1,11,3,0,5,4,17,7,13,10,6,2] [] Required := by
  refine advance 9 12 ?_ step450649
  decide +kernel

theorem step446359 : Forces 13 101 17 [1,11,3,0,5,4,0,7,13,10,6,2] [] Required := by
  refine splitGap ?_ step449785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449786⟩, True.intro⟩, True.intro⟩, step449787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438032 : Forces 13 101 16 [1,11,3,0,5,4,0,7,13,10,6,2] [] Required := by
  refine advance 9 11 ?_ step446359
  decide +kernel

theorem step417384 : Forces 13 101 15 [1,11,3,0,5,4,0,7,13,10,6,2] [] Required := by
  refine advance 0 3 ?_ step438032
  decide +kernel

theorem step376017 : Forces 13 101 14 [1,11,3,0,5,4,0,7,13,10,6,2] [] Required := by
  refine advance 1 3 ?_ step417384
  decide +kernel

theorem step301381 : Forces 13 101 13 [1,11,3,0,5,4,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step376014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376015⟩, True.intro⟩, True.intro⟩, step376016⟩, True.intro⟩, step376017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step208953 : Forces 13 101 12 [1,11,3,0,5,4,0,7,0,10,6,2] [] Required := by
  refine advance 0 2 ?_ step301381
  decide +kernel

theorem step208954 : Forces 13 101 12 [1,0,3,11,5,4,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step208955 : Forces 13 101 12 [1,0,3,0,5,4,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step208956 : Forces 13 101 12 [1,0,3,0,5,4,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step132513 : Forces 13 101 11 [1,0,3,0,5,4,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step208952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208953⟩, True.intro⟩, step208954⟩, True.intro⟩, True.intro⟩, step208955⟩, True.intro⟩, step208956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72930 : Forces 13 101 10 [1,0,3,0,5,4,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step132508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132509⟩, True.intro⟩, step132510⟩, True.intro⟩, True.intro⟩, step132511⟩, True.intro⟩, step132512⟩, step132513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33877 : Forces 13 101 9 [1,0,3,0,5,4,0,7,0,0,6,2] [] Required := by
  refine advance 4 6 ?_ step72930
  decide +kernel

theorem step14940 : Forces 13 101 8 [1,0,3,0,5,4,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33877
  decide +kernel

theorem step132514 : Forces 13 101 11 [1,0,3,0,5,4,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step132515 : Forces 13 101 11 [1,10,3,0,5,4,0,0,7,0,6,2] [] Required := by
  refine priced 10003 [(577,p 0x19314932a92730939478e41862083102),(385,p 0x64c5249a239cc1ce51a2906),(1538,p 0x294a2239ce),(385,p 0xa5284210)] ?_
  decide +kernel

theorem step132516 : Forces 13 101 11 [1,0,3,10,5,4,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step208957 : Forces 13 101 12 [1,0,3,0,5,4,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step208958 : Forces 13 101 12 [1,11,3,0,5,4,10,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step208959 : Forces 13 101 12 [1,0,3,11,5,4,10,0,7,0,6,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step208960 : Forces 13 101 12 [1,0,3,0,5,4,10,11,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x326292314814a38f1c831a3082),(833,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step208961 : Forces 13 101 12 [1,0,3,0,5,4,10,0,7,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step132517 : Forces 13 101 11 [1,0,3,0,5,4,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step208957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208958⟩, True.intro⟩, step208959⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208960⟩, True.intro⟩, step208961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132518 : Forces 13 101 11 [1,0,3,0,5,4,0,10,7,0,6,2] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e610728d1883122082),(263,p 0x14a50f1ce60e1882),(263,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step132519 : Forces 13 101 11 [1,0,3,0,5,4,0,0,7,10,6,2] [] Required := by
  refine priced 10001 [(366,p 0x65324e610728d1883122082),(732,p 0x5511ce60e728d14830e1882),(243,p 0x4d11ce60e728d14830e1882),(732,p 0x4d11ce60e728b10830e1882),(244,p 0x131ce70e1882)] ?_
  decide +kernel

theorem step72931 : Forces 13 101 10 [1,0,3,0,5,4,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step132514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132515⟩, True.intro⟩, step132516⟩, True.intro⟩, True.intro⟩, step132517⟩, step132518⟩, True.intro⟩, step132519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33878 : Forces 13 101 9 [1,0,3,0,5,4,0,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step72931
  decide +kernel

theorem step14941 : Forces 13 101 8 [1,0,3,0,5,4,0,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33878
  decide +kernel

theorem step14942 : Forces 13 101 8 [1,0,3,0,5,4,0,0,0,7,6,2] [] Required := by
  refine priced 40 [(1,p 0x1965320e610728d1883162882),(3,p 0x1955120e610728d18830e1882),(2,p 0x194d120e610728d18830e1882),(3,p 0x4d11ce70e1882)] ?_
  decide +kernel

theorem step6905 : Forces 13 101 7 [1,0,3,0,5,4,0,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step14936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14937⟩, True.intro⟩, step14938⟩, True.intro⟩, True.intro⟩, step14939⟩, step14940⟩, step14941⟩, step14942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2809 : Forces 13 101 6 [1,0,3,0,5,4,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6899⟩, True.intro⟩, step6900⟩, True.intro⟩, True.intro⟩, step6901⟩, step6902⟩, step6903⟩, step6904⟩, step6905⟩, True.intro⟩
  decide +kernel

theorem step6906 : Forces 13 101 7 [1,0,3,0,0,4,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f1483162882),(1,p 0x196594c941c420c3cd1083122082),(1,p 0x32ca6990838d14840e1882)] ?_
  decide +kernel

theorem step6907 : Forces 13 101 7 [1,6,3,0,0,4,5,0,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 9 ?_
  decide +kernel

theorem step6908 : Forces 13 101 7 [1,0,3,6,0,4,5,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 9 ?_
  decide +kernel

theorem step6909 : Forces 13 101 7 [1,0,3,0,6,4,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step6910 : Forces 13 101 7 [1,0,3,0,0,4,5,6,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step14943 : Forces 13 101 8 [1,0,3,0,0,4,5,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step14944 : Forces 13 101 8 [1,7,3,0,0,4,5,0,6,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x6593149264a0e25061e68a41842082102),(715,p 0x6592949264a0e25061e58841842082102),(1428,p 0xcaa529221081a2108)] ?_
  decide +kernel

theorem step14945 : Forces 13 101 8 [1,0,3,7,0,4,5,0,6,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step14946 : Forces 13 101 8 [1,0,3,0,7,4,5,0,6,0,0,2] [] Required := by
  refine priced 10001 [(429,p 0x659314932620e290614828f1c831a3082),(285,p 0x65931492e520e250612828f1c831a3082),(715,p 0x65529490e1882)] ?_
  decide +kernel

theorem step14947 : Forces 13 101 8 [1,0,3,0,0,4,5,7,6,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step14948 : Forces 13 101 8 [1,0,3,0,0,4,5,0,6,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step14949 : Forces 13 101 8 [1,0,3,0,0,4,5,0,6,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step6911 : Forces 13 101 7 [1,0,3,0,0,4,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step14943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14944⟩, True.intro⟩, step14945⟩, step14946⟩, True.intro⟩, True.intro⟩, step14947⟩, True.intro⟩, step14948⟩, step14949⟩, True.intro⟩
  decide +kernel

theorem step6912 : Forces 13 101 7 [1,0,3,0,0,4,5,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51954941c420c3cd1883122082),(1,p 0xc98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step14950 : Forces 13 101 8 [1,0,3,0,0,4,5,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f1483162882),(1,p 0x6594c941c420c3cd1083122082),(1,p 0xca6990838d14840e1882)] ?_
  decide +kernel

theorem step14951 : Forces 13 101 8 [1,7,3,0,0,4,5,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14952 : Forces 13 101 8 [1,0,3,7,0,4,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(288,p 0x32caa4a0e25062239481ca3122082),(481,p 0x32ca64a0e25061e314814a3122082),(289,p 0x19653250710830f18a4122082),(480,p 0x195d3250710830f18a4122082),(193,p 0x65344841c420c18a50e1882),(384,p 0xa5284210)] ?_
  decide +kernel

theorem step14953 : Forces 13 101 8 [1,0,3,0,7,4,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(357,p 0x32caa4a0e250612828f1c83162882),(714,p 0x32ca64a0e210610828d14830e1882),(715,p 0xcaa990838b10830e1882),(357,p 0x55321080e1882)] ?_
  decide +kernel

theorem step14954 : Forces 13 101 8 [1,0,3,0,0,4,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(92,p 0x32c98940c49c624c4d120831e3882),(917,p 0x32c94940949c4a4c44d1483122082),(230,p 0xca64a503c91083122082),(206,p 0xca64a503c910830e1882),(229,p 0x324a5234910830e1882),(69,p 0x62942c910830e1882)] ?_
  decide +kernel

theorem step132520 : Forces 13 101 11 [1,0,3,0,0,4,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step301382 : Forces 13 101 13 [1,10,3,0,0,4,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step301383 : Forces 13 101 13 [1,10,3,12,0,4,5,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step438033 : Forces 13 101 16 [1,10,3,0,12,4,5,0,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438034 : Forces 13 101 16 [1,10,3,15,12,4,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(526,p 0x64c524a9283894184a0a),(1053,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step449788 : Forces 13 101 18 [1,10,3,0,12,4,5,15,7,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449789 : Forces 13 101 18 [1,10,3,17,12,4,5,15,7,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step449790 : Forces 13 101 18 [1,10,3,0,12,4,5,15,7,17,6,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step446360 : Forces 13 101 17 [1,10,3,0,12,4,5,15,7,0,6,2] [] Required := by
  refine splitGap ?_ step449788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438035 : Forces 13 101 16 [1,10,3,0,12,4,5,15,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step446360
  decide +kernel

theorem step438036 : Forces 13 101 16 [1,10,3,0,12,4,5,0,7,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step417385 : Forces 13 101 15 [1,10,3,0,12,4,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step438033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438035⟩, True.intro⟩, step438036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376018 : Forces 13 101 14 [1,10,3,0,12,4,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step417385
  decide +kernel

theorem step301384 : Forces 13 101 13 [1,10,3,0,12,4,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step376018
  decide +kernel

theorem step301385 : Forces 13 101 13 [1,10,3,0,0,4,5,12,7,0,6,2] [] Required := by
  refine priced 10001 [(909,p 0x1931492268a41842082102),(455,p 0x1931491e68841842082102),(454,p 0x64a5247922106)] ?_
  decide +kernel

theorem step301386 : Forces 13 101 13 [1,10,3,0,0,4,5,0,7,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e21061e58841842082102),(1666,p 0x21081a2108)] ?_
  decide +kernel

theorem step208962 : Forces 13 101 12 [1,10,3,0,0,4,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step301382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step301383⟩, step301384⟩, True.intro⟩, True.intro⟩, step301385⟩, True.intro⟩, step301386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132521 : Forces 13 101 11 [1,10,3,0,0,4,5,0,7,0,6,2] [] Required := by
  refine advance 0 2 ?_ step208962
  decide +kernel

theorem step132522 : Forces 13 101 11 [1,0,3,10,0,4,5,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step208963 : Forces 13 101 12 [1,0,3,0,10,4,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step208964 : Forces 13 101 12 [1,11,3,0,10,4,5,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step208965 : Forces 13 101 12 [1,0,3,11,10,4,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step208966 : Forces 13 101 12 [1,0,3,0,10,4,5,11,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x326292314814a38f1c831a3082),(833,p 0x19314914a40d14830e1882)] ?_
  decide +kernel

theorem step208967 : Forces 13 101 12 [1,0,3,0,10,4,5,0,7,11,6,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step132523 : Forces 13 101 11 [1,0,3,0,10,4,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step208963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step208964⟩, True.intro⟩, step208965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step208966⟩, True.intro⟩, step208967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132524 : Forces 13 101 11 [1,0,3,0,0,4,5,10,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step132525 : Forces 13 101 11 [1,0,3,0,0,4,5,0,7,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step72932 : Forces 13 101 10 [1,0,3,0,0,4,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step132520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132521⟩, True.intro⟩, step132522⟩, step132523⟩, True.intro⟩, True.intro⟩, step132524⟩, True.intro⟩, step132525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33879 : Forces 13 101 9 [1,0,3,0,0,4,5,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step72932
  decide +kernel

theorem step14955 : Forces 13 101 8 [1,0,3,0,0,4,5,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33879
  decide +kernel

theorem step14956 : Forces 13 101 8 [1,0,3,0,0,4,5,0,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x1954941c4a0c3cd1883122082),(1,p 0x1544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step6913 : Forces 13 101 7 [1,0,3,0,0,4,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step14950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14951⟩, True.intro⟩, step14952⟩, step14953⟩, True.intro⟩, True.intro⟩, step14954⟩, step14955⟩, step14956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2810 : Forces 13 101 6 [1,0,3,0,0,4,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step6906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6907⟩, True.intro⟩, step6908⟩, step6909⟩, True.intro⟩, True.intro⟩, step6910⟩, step6911⟩, step6912⟩, step6913⟩, True.intro⟩
  decide +kernel

end Pure13L101
