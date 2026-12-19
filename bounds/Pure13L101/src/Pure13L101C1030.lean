import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6922 : Forces 13 101 7 [1,0,3,0,0,4,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step6923 : Forces 13 101 7 [1,6,3,0,0,4,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(152,p 0xcb2629265528e62678e41862083102),(50,p 0xcb2629265528e62668c41862083102),(404,p 0xcb2629255324e61e68a41842082102),(1313,p 0x32b94a4933c73986922106),(909,p 0xc94a5133c73986922106),(101,p 0xc94a5113c7398314a)] ?_
  decide +kernel

theorem step6924 : Forces 13 101 7 [1,0,3,6,0,4,0,0,5,0,0,2] [] Required := by
  refine priced 500 [(18,p 0xcb2629265324e61e394818a3162882),(6,p 0xcb2629255324e61e394818a3162882),(10,p 0xcb2629255324e61e314818a3122082),(8,p 0xcb2629255324e61e314814a3122082),(10,p 0xcb262924d324e61e314814a3122082),(2,p 0x659314926990730f18a4122082),(8,p 0x659314926990730d18a4122082),(10,p 0x6592d4926990730d18a4122082),(5,p 0x62d64cf1ce60e1882)] ?_
  decide +kernel

theorem step14979 : Forces 13 101 8 [1,0,3,0,6,4,0,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step14980 : Forces 13 101 8 [1,7,3,0,6,4,0,0,5,0,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step14981 : Forces 13 101 8 [1,0,3,7,6,4,0,0,5,0,0,2] [] Required := by
  refine collision 2 4 4 6 10 ?_
  decide +kernel

theorem step14982 : Forces 13 101 8 [1,0,3,0,6,4,7,0,5,0,0,2] [] Required := by
  refine priced 10001 [(429,p 0x659314932620e290614828f1c831a3082),(285,p 0x65931492e520e250612828f1c831a3082),(715,p 0x65529490e1882)] ?_
  decide +kernel

theorem step14983 : Forces 13 101 8 [1,0,3,0,6,4,0,7,5,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step14984 : Forces 13 101 8 [1,0,3,0,6,4,0,0,5,7,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step33913 : Forces 13 101 9 [1,0,3,0,6,4,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step33914 : Forces 13 101 9 [1,8,3,0,6,4,0,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33915 : Forces 13 101 9 [1,0,3,8,6,4,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step33916 : Forces 13 101 9 [1,0,3,0,6,4,8,0,5,0,7,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932520e250612828f1c83162882),(357,p 0x64c524992838b14830e1882),(715,p 0x294a0e1882)] ?_
  decide +kernel

theorem step33917 : Forces 13 101 9 [1,0,3,0,6,4,0,8,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41524e610728d1883162882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step33918 : Forces 13 101 9 [1,0,3,0,6,4,0,0,5,8,7,2] [] Required := by
  refine priced 10000 [(208,p 0x6551ce60e728d1883162882),(417,p 0x5531ce60e728d14830e1882),(833,p 0x5531ce60e728b14830e1882),(417,p 0x4d11ce60e728b14830e1882),(417,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step14985 : Forces 13 101 8 [1,0,3,0,6,4,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33914⟩, True.intro⟩, step33915⟩, True.intro⟩, True.intro⟩, step33916⟩, step33917⟩, True.intro⟩, step33918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6925 : Forces 13 101 7 [1,0,3,0,6,4,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step14979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14980⟩, True.intro⟩, step14981⟩, True.intro⟩, True.intro⟩, step14982⟩, step14983⟩, True.intro⟩, step14984⟩, step14985⟩, True.intro⟩
  decide +kernel

theorem step14986 : Forces 13 101 8 [1,0,3,0,0,4,6,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step14987 : Forces 13 101 8 [1,7,3,0,0,4,6,0,5,0,0,2] [] Required := by
  refine collision 1 3 5 7 10 ?_
  decide +kernel

theorem step14988 : Forces 13 101 8 [1,0,3,7,0,4,6,0,5,0,0,2] [] Required := by
  refine collision 2 4 5 7 10 ?_
  decide +kernel

theorem step14989 : Forces 13 101 8 [1,0,3,0,7,4,6,0,5,0,0,2] [] Required := by
  refine priced 10001 [(429,p 0x659314932620e290614828f1c831a3082),(285,p 0x65931492e520e250612828f1c831a3082),(715,p 0x65529490e1882)] ?_
  decide +kernel

theorem step14990 : Forces 13 101 8 [1,0,3,0,0,4,6,7,5,0,0,2] [] Required := by
  refine priced 10 [(1,p 0xcb262923cb1483122082),(1,p 0xcb252923cb14830e1882)] ?_
  decide +kernel

theorem step14991 : Forces 13 101 8 [1,0,3,0,0,4,6,0,5,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step33919 : Forces 13 101 9 [1,0,3,0,0,4,6,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step33920 : Forces 13 101 9 [1,8,3,0,0,4,6,0,5,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33921 : Forces 13 101 9 [1,0,3,8,0,4,6,0,5,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e25062239481ca3162882),(263,p 0x193149264a0e25061e314814a3122082),(263,p 0x193149264a0e21061e294814a3122082),(790,p 0x192d49264a0e21061e294814a3122082)] ?_
  decide +kernel

theorem step33922 : Forces 13 101 9 [1,0,3,0,8,4,6,0,5,0,7,2] [] Required := by
  refine priced 10000 [(109,p 0x19314932620e290612828f1c831a3082),(543,p 0x19314932520e290612828f1c831a3082),(435,p 0x64b524990838910830e1882),(435,p 0x294a0e1882)] ?_
  decide +kernel

theorem step33923 : Forces 13 101 9 [1,0,3,0,0,4,6,8,5,0,7,2] [] Required := by
  refine priced 10002 [(658,p 0xc98a48c520628e4cf1883162882),(263,p 0x64c5245a903cb1483122082),(395,p 0x2c910830e1882),(395,p 0xb10840e1882)] ?_
  decide +kernel

theorem step33924 : Forces 13 101 9 [1,0,3,0,0,4,6,0,5,8,7,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step14992 : Forces 13 101 8 [1,0,3,0,0,4,6,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33920⟩, True.intro⟩, step33921⟩, step33922⟩, True.intro⟩, True.intro⟩, step33923⟩, True.intro⟩, step33924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6926 : Forces 13 101 7 [1,0,3,0,0,4,6,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step14986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14987⟩, True.intro⟩, step14988⟩, step14989⟩, True.intro⟩, True.intro⟩, step14990⟩, True.intro⟩, step14991⟩, step14992⟩, True.intro⟩
  decide +kernel

theorem step6927 : Forces 13 101 7 [1,0,3,0,0,4,0,6,5,0,0,2] [] Required := by
  refine priced 10004 [(132,p 0xcb2629231482a51cc4cd18831a3082),(921,p 0xcb2629231482649cc44d1883122082),(131,p 0x19294a2649cc34910830e1882),(132,p 0x19294a2239cc2c910830e1882),(526,p 0x18b58b10840e1882)] ?_
  decide +kernel

theorem step6928 : Forces 13 101 7 [1,0,3,0,0,4,0,0,5,6,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step14993 : Forces 13 101 8 [1,0,3,0,0,4,0,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step14994 : Forces 13 101 8 [1,7,3,0,0,4,0,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step14995 : Forces 13 101 8 [1,0,3,7,0,4,0,0,5,0,6,2] [] Required := by
  refine priced 10002 [(231,p 0x32629265324e61e394818a3162882),(77,p 0x32629265324e61e314818a3162882),(230,p 0x3262925d324e61e314818a3162882),(308,p 0x32629255324e61e314814a3122082),(231,p 0x3262924d324e61e314814a3122082),(308,p 0x3262924d320e61a314814a3122082),(153,p 0x2639ce14a50e1882)] ?_
  decide +kernel

theorem step72952 : Forces 13 101 10 [1,0,3,0,7,4,0,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step72953 : Forces 13 101 10 [1,9,3,0,7,4,0,0,5,0,6,2] [] Required := by
  refine priced 10003 [(397,p 0x19314932992730939478e41862083102),(159,p 0x19314932992730839468c41862083102),(317,p 0x1931492688e730739468c41842082102),(3095,p 0x294a2239ce)] ?_
  decide +kernel

theorem step72954 : Forces 13 101 10 [1,0,3,9,7,4,0,0,5,0,6,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step132537 : Forces 13 101 11 [1,0,3,0,7,4,9,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132538 : Forces 13 101 11 [1,10,3,0,7,4,9,0,5,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step132539 : Forces 13 101 11 [1,0,3,10,7,4,9,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step132540 : Forces 13 101 11 [1,0,3,0,7,4,9,10,5,0,6,2] [] Required := by
  refine priced 10003 [(789,p 0x19314918a40d1883162882),(264,p 0x19314918a40d1883122082),(526,p 0x294a0e1882)] ?_
  decide +kernel

theorem step132541 : Forces 13 101 11 [1,0,3,0,7,4,9,0,5,10,6,2] [] Required := by
  refine priced 10001 [(366,p 0x324a0e250610828d1883122082),(732,p 0xa90838d14830e1882),(243,p 0x990838d14830e1882),(732,p 0x990838b10830e1882),(244,p 0x25080e1882)] ?_
  decide +kernel

theorem step72955 : Forces 13 101 10 [1,0,3,0,7,4,9,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step132537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132538⟩, True.intro⟩, step132539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132540⟩, True.intro⟩, step132541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72956 : Forces 13 101 10 [1,0,3,0,7,4,0,9,5,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x19314918a41524e612728d1883162882),(526,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e612728d1883122082),(263,p 0x52941ce70e1882),(263,p 0xe1882)] ?_
  decide +kernel

theorem step72957 : Forces 13 101 10 [1,0,3,0,7,4,0,0,5,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step33925 : Forces 13 101 9 [1,0,3,0,7,4,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step72952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72953⟩, True.intro⟩, step72954⟩, True.intro⟩, True.intro⟩, step72955⟩, step72956⟩, True.intro⟩, step72957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14996 : Forces 13 101 8 [1,0,3,0,7,4,0,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33925
  decide +kernel

theorem step72958 : Forces 13 101 10 [1,0,3,0,0,4,7,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step417386 : Forces 13 101 15 [1,9,3,0,0,4,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step417387 : Forces 13 101 15 [1,9,3,14,0,4,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step438037 : Forces 13 101 16 [1,9,3,0,14,4,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438038 : Forces 13 101 16 [1,9,3,15,14,4,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step446361 : Forces 13 101 17 [1,9,3,0,14,4,7,15,5,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446362 : Forces 13 101 17 [1,9,3,16,14,4,7,15,5,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x326292),(1428,p 0x5294)] ?_
  decide +kernel

theorem step446363 : Forces 13 101 17 [1,9,3,0,14,4,7,15,5,16,6,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step438039 : Forces 13 101 16 [1,9,3,0,14,4,7,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step446361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446364 : Forces 13 101 17 [1,9,3,0,14,4,7,0,5,15,6,2] [16] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step446365 : Forces 13 101 17 [1,9,3,16,14,4,7,0,5,15,6,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step446366 : Forces 13 101 17 [1,9,3,0,14,4,7,16,5,15,6,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step438040 : Forces 13 101 16 [1,9,3,0,14,4,7,0,5,15,6,2] [] Required := by
  refine splitGap ?_ step446364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417388 : Forces 13 101 15 [1,9,3,0,14,4,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step438037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438039⟩, True.intro⟩, step438040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417389 : Forces 13 101 15 [1,9,3,0,0,4,7,14,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1931491e68a41842082102),(834,p 0x1931491e58841842082102)] ?_
  decide +kernel

theorem step417390 : Forces 13 101 15 [1,9,3,0,0,4,7,0,5,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step376019 : Forces 13 101 14 [1,9,3,0,0,4,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step417386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417387⟩, step417388⟩, True.intro⟩, True.intro⟩, step417389⟩, True.intro⟩, step417390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301387 : Forces 13 101 13 [1,9,3,0,0,4,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376019
  decide +kernel

theorem step208973 : Forces 13 101 12 [1,9,3,0,0,4,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301387
  decide +kernel

theorem step132542 : Forces 13 101 11 [1,9,3,0,0,4,7,0,5,0,6,2] [] Required := by
  refine advance 5 7 ?_ step208973
  decide +kernel

theorem step72959 : Forces 13 101 10 [1,9,3,0,0,4,7,0,5,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132542
  decide +kernel

theorem step72960 : Forces 13 101 10 [1,0,3,9,0,4,7,0,5,0,6,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step132543 : Forces 13 101 11 [1,0,3,0,9,4,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132544 : Forces 13 101 11 [1,10,3,0,9,4,7,0,5,0,6,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step132545 : Forces 13 101 11 [1,0,3,10,9,4,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132546 : Forces 13 101 11 [1,0,3,0,9,4,7,10,5,0,6,2] [] Required := by
  refine priced 10003 [(789,p 0x19314918a40d1883162882),(264,p 0x19314918a40d1883122082),(526,p 0x294a0e1882)] ?_
  decide +kernel

theorem step132547 : Forces 13 101 11 [1,0,3,0,9,4,7,0,5,10,6,2] [] Required := by
  refine priced 10001 [(366,p 0x324a0e250610828d1883122082),(732,p 0xa90838d14830e1882),(243,p 0x990838d14830e1882),(732,p 0x990838b10830e1882),(244,p 0x25080e1882)] ?_
  decide +kernel

theorem step72961 : Forces 13 101 10 [1,0,3,0,9,4,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step132543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132544⟩, True.intro⟩, step132545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132546⟩, True.intro⟩, step132547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72962 : Forces 13 101 10 [1,0,3,0,0,4,7,9,5,0,6,2] [] Required := by
  refine priced 10001 [(10,p 0xc98a48c520628e4cf1c83162882),(98,p 0x64c524529044f1c83162882),(188,p 0x64c524529044d1483122082),(532,p 0x64c524529044b1483122082),(99,p 0x325a9244b1483122082),(187,p 0x325a923cb1483122082),(346,p 0x325a923cb1483121882),(187,p 0x325a923cb1083121882),(20,p 0x62941ca50e1882),(118,p 0x14a50e1082)] ?_
  decide +kernel

theorem step72963 : Forces 13 101 10 [1,0,3,0,0,4,7,0,5,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step33926 : Forces 13 101 9 [1,0,3,0,0,4,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step72958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72959⟩, True.intro⟩, step72960⟩, step72961⟩, True.intro⟩, True.intro⟩, step72962⟩, True.intro⟩, step72963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14997 : Forces 13 101 8 [1,0,3,0,0,4,7,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33926
  decide +kernel

theorem step14998 : Forces 13 101 8 [1,0,3,0,0,4,0,7,5,0,6,2] [] Required := by
  refine priced 10003 [(263,p 0x32629231482649cc44d1883162882),(790,p 0x32629231482649cc44d1883122082),(526,p 0x294a2239cc34910830e1882),(526,p 0xa1082)] ?_
  decide +kernel

theorem step14999 : Forces 13 101 8 [1,0,3,0,0,4,0,0,5,7,6,2] [] Required := by
  refine priced 9999 [(417,p 0xca641cc44d1883122082),(416,p 0xba641cc3cd1883122082),(417,p 0x9a241cc3cb14830e1882),(833,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6929 : Forces 13 101 7 [1,0,3,0,0,4,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step14993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step14994⟩, True.intro⟩, step14995⟩, step14996⟩, True.intro⟩, step14997⟩, step14998⟩, True.intro⟩, step14999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2812 : Forces 13 101 6 [1,0,3,0,0,4,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step6922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6923⟩, True.intro⟩, step6924⟩, step6925⟩, True.intro⟩, step6926⟩, step6927⟩, True.intro⟩, step6928⟩, step6929⟩, True.intro⟩
  decide +kernel

theorem step6930 : Forces 13 101 7 [1,0,3,0,0,4,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f1483162882),(1,p 0x19316a329a641cc3cd1083122082),(1,p 0x64c5a89a688e730d14840e1882)] ?_
  decide +kernel

theorem step6931 : Forces 13 101 7 [1,6,3,0,0,4,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(312,p 0xc98b51965528e62278e41862083102),(209,p 0xc98b51965524e62278c41862083102),(1250,p 0x3262d45534473986922106),(208,p 0x3262d44d13c73986922106)] ?_
  decide +kernel

theorem step6932 : Forces 13 101 7 [1,0,3,6,0,4,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(27,p 0xc98b51965930e622414820a31a3082),(245,p 0xc98b51965528e62241481ca31a3082),(27,p 0xc98b51965528e62241481ca3162882),(924,p 0xc98b51955120e61a314818a3122082),(380,p 0xc98b51545120e60e1882),(218,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step15000 : Forces 13 101 8 [1,0,3,0,6,4,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step15001 : Forces 13 101 8 [1,7,3,0,6,4,0,0,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 10 ?_
  decide +kernel

theorem step15002 : Forces 13 101 8 [1,0,3,7,6,4,0,0,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 10 ?_
  decide +kernel

theorem step15003 : Forces 13 101 8 [1,0,3,0,6,4,7,0,0,5,0,2] [] Required := by
  refine priced 10001 [(318,p 0x64c5a8cb2620e290614828f1c831e3882),(364,p 0x3262d4655250710830b14830e1882),(454,p 0x19316a2a990838b14830e1882),(182,p 0x19316a2a890838b14830e1882),(91,p 0x64c5a8aa2420e14840e1882),(364,p 0x64c5a89a2420e14840e1882),(91,p 0xc96b51321080e1882)] ?_
  decide +kernel

theorem step33927 : Forces 13 101 9 [1,0,3,0,6,4,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33928 : Forces 13 101 9 [1,8,3,0,6,4,0,7,0,5,0,2] [] Required := by
  refine priced 9999 [(537,p 0x3262d464c4a0a94730939478e41862083102),(124,p 0x3262d464c4a0990730839468c41862083102),(124,p 0x3262d454a4a0890730839468c41842082102),(1405,p 0xc96b5094a439ce)] ?_
  decide +kernel

theorem step33929 : Forces 13 101 9 [1,0,3,8,6,4,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step33930 : Forces 13 101 9 [1,0,3,0,6,4,8,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33931 : Forces 13 101 9 [1,0,3,0,6,4,0,7,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step33932 : Forces 13 101 9 [1,0,3,0,6,4,0,7,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step15004 : Forces 13 101 8 [1,0,3,0,6,4,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33928⟩, True.intro⟩, step33929⟩, True.intro⟩, True.intro⟩, step33930⟩, True.intro⟩, step33931⟩, True.intro⟩, step33932⟩, True.intro⟩
  decide +kernel

theorem step15005 : Forces 13 101 8 [1,0,3,0,6,4,0,0,7,5,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step15006 : Forces 13 101 8 [1,0,3,0,6,4,0,0,0,5,7,2] [] Required := by
  refine priced 10002 [(299,p 0x1965320e610728d1883122082),(671,p 0x1955120e610728d1883122082),(448,p 0x1955120e610728d14830e1882),(597,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step6933 : Forces 13 101 7 [1,0,3,0,6,4,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step15000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15001⟩, True.intro⟩, step15002⟩, True.intro⟩, True.intro⟩, step15003⟩, step15004⟩, step15005⟩, True.intro⟩, step15006⟩, True.intro⟩
  decide +kernel

theorem step6934 : Forces 13 101 7 [1,0,3,0,0,4,6,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51954941c420c3cd1883122082),(1,p 0xc98b5154c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step15007 : Forces 13 101 8 [1,0,3,0,0,4,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step15008 : Forces 13 101 8 [1,7,3,0,0,4,0,6,0,5,0,2] [] Required := by
  refine priced 10000 [(441,p 0x64c5a8c98941524e62268c41862083102),(294,p 0x64c5a8a94941120e61e68a41842082102),(589,p 0x19316a2a4a504483986922106),(735,p 0x19316a2a4a504473986922106),(294,p 0x294a)] ?_
  decide +kernel

theorem step15009 : Forces 13 101 8 [1,0,3,7,0,4,0,6,0,5,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step33933 : Forces 13 101 9 [1,0,3,0,7,4,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step33934 : Forces 13 101 9 [1,8,3,0,7,4,0,6,0,5,0,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step33935 : Forces 13 101 9 [1,0,3,8,7,4,0,6,0,5,0,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step33936 : Forces 13 101 9 [1,0,3,0,7,4,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step33937 : Forces 13 101 9 [1,0,3,0,7,4,0,6,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step72964 : Forces 13 101 10 [1,0,3,0,7,4,0,6,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step72965 : Forces 13 101 10 [1,9,3,0,7,4,0,6,0,5,8,2] [] Required := by
  refine collision 0 2 10 12 10 ?_
  decide +kernel

theorem step72966 : Forces 13 101 10 [1,0,3,9,7,4,0,6,0,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step72967 : Forces 13 101 10 [1,0,3,0,7,4,9,6,0,5,8,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step72968 : Forces 13 101 10 [1,0,3,0,7,4,0,6,9,5,8,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step33938 : Forces 13 101 9 [1,0,3,0,7,4,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step72964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step72965⟩, True.intro⟩, step72966⟩, True.intro⟩, True.intro⟩, step72967⟩, True.intro⟩, step72968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15010 : Forces 13 101 8 [1,0,3,0,7,4,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step33933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33934⟩, True.intro⟩, step33935⟩, True.intro⟩, True.intro⟩, step33936⟩, True.intro⟩, step33937⟩, True.intro⟩, step33938⟩, True.intro⟩
  decide +kernel

theorem step15011 : Forces 13 101 8 [1,0,3,0,0,4,7,6,0,5,0,2] [] Required := by
  refine priced 10000 [(326,p 0x64c5a8c98940c49c624c55120831e3882),(435,p 0x19316a2a4a5034b10830e1882),(652,p 0x19316a2a4a5034910830e1882),(435,p 0x64c5a8992940d10840e1882)] ?_
  decide +kernel

theorem step15012 : Forces 13 101 8 [1,0,3,0,0,4,0,6,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step33939 : Forces 13 101 9 [1,0,3,0,0,4,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step33940 : Forces 13 101 9 [1,8,3,0,0,4,0,6,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step33941 : Forces 13 101 9 [1,0,3,8,0,4,0,6,0,5,7,2] [] Required := by
  refine priced 10000 [(172,p 0xc98941930e622414820a31a3082),(345,p 0xc98941320e622314818a3122082),(345,p 0xc94941120e61e314818a3122082),(690,p 0x5494a0890730d14a4122082)] ?_
  decide +kernel

theorem step33942 : Forces 13 101 9 [1,0,3,0,8,4,0,6,0,5,7,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step33943 : Forces 13 101 9 [1,0,3,0,0,4,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step33944 : Forces 13 101 9 [1,0,3,0,0,4,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step15013 : Forces 13 101 8 [1,0,3,0,0,4,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step33939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step33940⟩, True.intro⟩, step33941⟩, step33942⟩, True.intro⟩, step33943⟩, True.intro⟩, step33944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6935 : Forces 13 101 7 [1,0,3,0,0,4,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step15007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15008⟩, True.intro⟩, step15009⟩, step15010⟩, True.intro⟩, step15011⟩, True.intro⟩, step15012⟩, True.intro⟩, step15013⟩, True.intro⟩
  decide +kernel

theorem step6936 : Forces 13 101 7 [1,0,3,0,0,4,0,0,6,5,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step15014 : Forces 13 101 8 [1,0,3,0,0,4,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step15015 : Forces 13 101 8 [1,7,3,0,0,4,0,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15016 : Forces 13 101 8 [1,0,3,7,0,4,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61a314818a3122082),(1666,p 0x89e39cc)] ?_
  decide +kernel

theorem step15017 : Forces 13 101 8 [1,0,3,0,7,4,0,0,0,5,6,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step15018 : Forces 13 101 8 [1,0,3,0,0,4,7,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step15019 : Forces 13 101 8 [1,0,3,0,0,4,0,7,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step15020 : Forces 13 101 8 [1,0,3,0,0,4,0,0,7,5,6,2] [] Required := by
  refine priced 9999 [(417,p 0xca641cc44d1883122082),(416,p 0xba641cc3cd1883122082),(417,p 0x9a241cc3cb14830e1882),(833,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step6937 : Forces 13 101 7 [1,0,3,0,0,4,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step15014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15015⟩, True.intro⟩, step15016⟩, step15017⟩, True.intro⟩, step15018⟩, step15019⟩, step15020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2813 : Forces 13 101 6 [1,0,3,0,0,4,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step6930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6931⟩, True.intro⟩, step6932⟩, step6933⟩, True.intro⟩, step6934⟩, step6935⟩, step6936⟩, True.intro⟩, step6937⟩, True.intro⟩
  decide +kernel

theorem step6938 : Forces 13 101 7 [1,0,3,0,0,4,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step6939 : Forces 13 101 7 [1,6,3,0,0,4,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6940 : Forces 13 101 7 [1,0,3,6,0,4,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6595d324e61e394818a3122082),(454,p 0x6594d324e61e314818a3122082),(455,p 0x6574d120e61a314814a3122082),(303,p 0x32aa6890730d14a4122082),(151,p 0x294a2239ce),(455,p 0x4210)] ?_
  decide +kernel

end Pure13L101
