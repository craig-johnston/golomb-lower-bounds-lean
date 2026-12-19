import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34278 : Forces 13 101 9 [1,0,3,0,0,0,0,4,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step34279 : Forces 13 101 9 [1,8,3,0,0,0,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step34280 : Forces 13 101 9 [1,0,3,8,0,0,0,4,0,6,5,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step73372 : Forces 13 101 10 [1,0,3,0,8,0,0,4,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step73373 : Forces 13 101 10 [1,9,3,0,8,0,0,4,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73374 : Forces 13 101 10 [1,0,3,9,8,0,0,4,0,6,5,2] [] Required := by
  refine priced 10000 [(48,p 0xc989417549314418820c31a3082),(104,p 0xc98941754931439881cc31a3082),(48,p 0xc98941754831439881cc31a3082),(19,p 0xc98941744831439881cc3162882),(200,p 0xc989417448314318818c3162882),(200,p 0xc989415448314318818c3162882),(19,p 0xc969415448314318818c3162882),(19,p 0x64b4a08a2398a18c4162882),(57,p 0x325a504511cc5122082),(38,p 0x3252504511cc5122082),(19,p 0x2a525045118c5122082),(915,p 0x525244f18c50e1882)] ?_
  decide +kernel

theorem step132800 : Forces 13 101 11 [1,0,3,0,8,9,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132801 : Forces 13 101 11 [1,10,3,0,8,9,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132802 : Forces 13 101 11 [1,0,3,10,8,9,0,4,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step301473 : Forces 13 101 13 [1,0,3,0,8,9,10,4,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step301474 : Forces 13 101 13 [1,12,3,0,8,9,10,4,0,6,5,2] [] Required := by
  refine collision 0 2 9 12 13 ?_
  decide +kernel

theorem step301475 : Forces 13 101 13 [1,0,3,12,8,9,10,4,0,6,5,2] [] Required := by
  refine collision 2 5 5 8 23 ?_
  decide +kernel

theorem step301476 : Forces 13 101 13 [1,0,3,0,8,9,10,4,12,6,5,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step209184 : Forces 13 101 12 [1,0,3,0,8,9,10,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step301473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step301474⟩, True.intro⟩, step301475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132803 : Forces 13 101 11 [1,0,3,0,8,9,10,4,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step209184
  decide +kernel

theorem step132804 : Forces 13 101 11 [1,0,3,0,8,9,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step73375 : Forces 13 101 10 [1,0,3,0,8,9,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step132800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132801⟩, True.intro⟩, step132802⟩, True.intro⟩, True.intro⟩, step132803⟩, True.intro⟩, step132804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73376 : Forces 13 101 10 [1,0,3,0,8,0,9,4,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step73377 : Forces 13 101 10 [1,0,3,0,8,0,0,4,9,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step34281 : Forces 13 101 9 [1,0,3,0,8,0,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step73372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73373⟩, True.intro⟩, step73374⟩, True.intro⟩, step73375⟩, step73376⟩, True.intro⟩, step73377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73378 : Forces 13 101 10 [1,0,3,0,0,8,0,4,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73379 : Forces 13 101 10 [1,9,3,0,0,8,0,4,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73380 : Forces 13 101 10 [1,0,3,9,0,8,0,4,0,6,5,2] [] Required := by
  refine priced 10002 [(862,p 0xc98941320e622314818a3122082),(345,p 0xa92941120e61a294814a3122082),(517,p 0x4c94a0890730d14a40e1882),(173,p 0x25292239cc14a50e1882)] ?_
  decide +kernel

theorem step132805 : Forces 13 101 11 [1,0,3,0,9,8,0,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step132806 : Forces 13 101 11 [1,10,3,0,9,8,0,4,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132807 : Forces 13 101 11 [1,0,3,10,9,8,0,4,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132808 : Forces 13 101 11 [1,0,3,0,9,8,10,4,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x19312812938d1883122082),(1,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step132809 : Forces 13 101 11 [1,0,3,0,9,8,0,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step73381 : Forces 13 101 10 [1,0,3,0,9,8,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step132805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132806⟩, True.intro⟩, step132807⟩, True.intro⟩, True.intro⟩, step132808⟩, True.intro⟩, step132809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73382 : Forces 13 101 10 [1,0,3,0,0,8,9,4,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step73383 : Forces 13 101 10 [1,0,3,0,0,8,0,4,9,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step34282 : Forces 13 101 9 [1,0,3,0,0,8,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step73378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73379⟩, True.intro⟩, step73380⟩, step73381⟩, True.intro⟩, step73382⟩, True.intro⟩, step73383⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73384 : Forces 13 101 10 [1,0,3,0,0,0,8,4,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step73385 : Forces 13 101 10 [1,9,3,0,0,0,8,4,0,6,5,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73386 : Forces 13 101 10 [1,0,3,9,0,0,8,4,0,6,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step132810 : Forces 13 101 11 [1,0,3,0,9,0,8,4,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step132811 : Forces 13 101 11 [1,10,3,0,9,0,8,4,0,6,5,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step132812 : Forces 13 101 11 [1,0,3,10,9,0,8,4,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step132813 : Forces 13 101 11 [1,0,3,0,9,10,8,4,0,6,5,2] [] Required := by
  refine priced 10004 [(303,p 0x32625031271493111c83162882),(455,p 0x19312814938d1883122082),(1212,p 0x12948910830e1882)] ?_
  decide +kernel

theorem step132814 : Forces 13 101 11 [1,0,3,0,9,0,8,4,10,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step73387 : Forces 13 101 10 [1,0,3,0,9,0,8,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step132810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132811⟩, True.intro⟩, step132812⟩, True.intro⟩, step132813⟩, True.intro⟩, True.intro⟩, step132814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73388 : Forces 13 101 10 [1,0,3,0,0,9,8,4,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0xc98940c49c524c4512083162882),(334,p 0xc98940b49c4a4c44d1883122082),(1333,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step73389 : Forces 13 101 10 [1,0,3,0,0,0,8,4,9,6,5,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step34283 : Forces 13 101 9 [1,0,3,0,0,0,8,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step73384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73385⟩, True.intro⟩, step73386⟩, step73387⟩, step73388⟩, True.intro⟩, True.intro⟩, step73389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34284 : Forces 13 101 9 [1,0,3,0,0,0,0,4,8,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step15257 : Forces 13 101 8 [1,0,3,0,0,0,0,4,0,6,5,2] [] Required := by
  refine splitGap ?_ step34278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34279⟩, True.intro⟩, step34280⟩, step34281⟩, step34282⟩, step34283⟩, True.intro⟩, step34284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7035 : Forces 13 101 7 [1,0,3,0,0,0,0,4,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step15257
  decide +kernel

theorem step2833 : Forces 13 101 6 [1,0,3,0,0,0,0,0,4,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

theorem step2834 : Forces 13 101 6 [1,5,3,0,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0x1964c524aa699e68a41852082902),(385,p 0x1964c524aa699e58a41842082102),(384,p 0x65529492679e6922106),(1154,p 0x19294a2279a294a)] ?_
  decide +kernel

theorem step2835 : Forces 13 101 6 [1,0,3,5,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 5001 [(9,p 0x1964c524ca699e394818a3162882),(262,p 0x1964c524aa699e394818a3162882),(9,p 0x1964c524aa699a314818a3162882),(27,p 0x1964c524aa699a314814a3162882),(379,p 0x1964c524aa699a314814a3122082),(18,p 0x1964c5249a6796294814a3122082),(9,p 0x1964c5249a6696294814a3122082),(18,p 0x64a5289a6696294814a3122082)] ?_
  decide +kernel

theorem step7036 : Forces 13 101 7 [1,0,3,0,5,0,0,0,4,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step7037 : Forces 13 101 7 [1,6,3,0,5,0,0,0,4,0,0,2] [] Required := by
  refine priced 10003 [(606,p 0xcb262925554c831468c41852082902),(303,p 0xcb2629255344731468a41852082902),(152,p 0xcb2629255344731458a41852082902),(151,p 0x65529492679a318a),(1515,p 0x64a52889e318c),(152,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step7038 : Forces 13 101 7 [1,0,3,6,5,0,0,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step15258 : Forces 13 101 8 [1,0,3,0,5,6,0,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f1483162882),(1,p 0xcb262924d320e60e728d1083122082),(1,p 0x64c5289a239cc14840e1882)] ?_
  decide +kernel

theorem step15259 : Forces 13 101 8 [1,7,3,0,5,6,0,0,4,0,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step15260 : Forces 13 101 8 [1,0,3,7,5,6,0,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a4994c939841ca1ce4162882),(1,p 0x1964c5249a641cc1ce5122082),(1,p 0x3262944d11ce60e1882)] ?_
  decide +kernel

theorem step15261 : Forces 13 101 8 [1,0,3,0,5,6,7,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15262 : Forces 13 101 8 [1,0,3,0,5,6,0,7,4,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step15263 : Forces 13 101 8 [1,0,3,0,5,6,0,0,4,7,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step34285 : Forces 13 101 9 [1,0,3,0,5,6,0,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step34286 : Forces 13 101 9 [1,8,3,0,5,6,0,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34287 : Forces 13 101 9 [1,0,3,8,5,6,0,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 6 11 ?_
  decide +kernel

theorem step132815 : Forces 13 101 11 [1,0,3,0,5,6,8,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132816 : Forces 13 101 11 [1,10,3,0,5,6,8,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132817 : Forces 13 101 11 [1,0,3,10,5,6,8,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132818 : Forces 13 101 11 [1,0,3,0,5,6,8,10,4,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step132819 : Forces 13 101 11 [1,0,3,0,5,6,8,0,4,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step73390 : Forces 13 101 10 [1,0,3,0,5,6,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step132815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132816⟩, True.intro⟩, step132817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132818⟩, True.intro⟩, step132819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34288 : Forces 13 101 9 [1,0,3,0,5,6,8,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step73390
  decide +kernel

theorem step34289 : Forces 13 101 9 [1,0,3,0,5,6,0,8,4,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d1883162882),(1,p 0x19314918a41524e610728d1883162882),(1,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step34290 : Forces 13 101 9 [1,0,3,0,5,6,0,0,4,8,7,2] [] Required := by
  refine priced 9998 [(357,p 0x65324e60e728d1883122082),(714,p 0x55320e60e728d18830e1882),(1250,p 0x2678e730910830e1882)] ?_
  decide +kernel

theorem step15264 : Forces 13 101 8 [1,0,3,0,5,6,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step34285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34286⟩, True.intro⟩, step34287⟩, True.intro⟩, True.intro⟩, step34288⟩, step34289⟩, True.intro⟩, step34290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7039 : Forces 13 101 7 [1,0,3,0,5,6,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step15258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15259⟩, True.intro⟩, step15260⟩, True.intro⟩, True.intro⟩, step15261⟩, step15262⟩, True.intro⟩, step15263⟩, step15264⟩, True.intro⟩
  decide +kernel

theorem step15265 : Forces 13 101 8 [1,0,3,0,5,0,6,0,4,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step73391 : Forces 13 101 10 [1,7,3,0,5,0,6,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step73392 : Forces 13 101 10 [1,7,3,9,5,0,6,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step73393 : Forces 13 101 10 [1,7,3,0,5,9,6,0,4,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98a495290712830941478c41852082902),(313,p 0xcaa52924c841c2108),(1562,p 0x32a94a4884202108),(1250,p 0xc94a5084202108)] ?_
  decide +kernel

theorem step73394 : Forces 13 101 10 [1,7,3,0,5,0,6,9,4,0,0,2] [] Required := by
  refine priced 9998 [(45,p 0x32c98a48c520628e54a31478c41852082902),(319,p 0x32c98a48c520528e4c931468a41852082902),(454,p 0x32c98a48a520528e4c931468a41852082902),(318,p 0x32c98a48a520528e3c731458a41852082902),(1182,p 0xc5ac318c)] ?_
  decide +kernel

theorem step73395 : Forces 13 101 10 [1,7,3,0,5,0,6,0,4,9,0,2] [] Required := by
  refine priced 10001 [(213,p 0x3262d431692a520e4c831478c41852082902),(1276,p 0x3262d431692a4a0e44731458a41842082102),(426,p 0x62d621081e318a),(213,p 0xb5ac318c)] ?_
  decide +kernel

theorem step73396 : Forces 13 101 10 [1,7,3,0,5,0,6,0,4,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step34291 : Forces 13 101 9 [1,7,3,0,5,0,6,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step73391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step73392⟩, True.intro⟩, step73393⟩, True.intro⟩, step73394⟩, True.intro⟩, step73395⟩, step73396⟩, True.intro⟩
  decide +kernel

theorem step15266 : Forces 13 101 8 [1,7,3,0,5,0,6,0,4,0,0,2] [] Required := by
  refine advance 0 2 ?_ step34291
  decide +kernel

theorem step15267 : Forces 13 101 8 [1,0,3,7,5,0,6,0,4,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32c98a499250726418a1cc4162882),(1,p 0x32c98a493250722398a18c4122082),(1,p 0x64c528990838f18c50e1882)] ?_
  decide +kernel

theorem step15268 : Forces 13 101 8 [1,0,3,0,5,7,6,0,4,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15269 : Forces 13 101 8 [1,0,3,0,5,0,6,7,4,0,0,2] [] Required := by
  refine priced 9998 [(166,p 0x659314918a40c51c992628f1883162882),(622,p 0x659314918a40a51c992628f1883162882),(166,p 0x659314918a40a51c88e628b1483162882),(125,p 0xc94a50f1cc50e1882)] ?_
  decide +kernel

theorem step15270 : Forces 13 101 8 [1,0,3,0,5,0,6,0,4,7,0,2] [] Required := by
  refine priced 10004 [(36,p 0x64c5a862d264c41ca94628f1c831e3882),(393,p 0x64c5a862d254a41c990628f1c83162882),(1178,p 0x64c5a862d254941c78e628b14830e1882),(107,p 0x18b58f18c50e1882)] ?_
  decide +kernel

theorem step34292 : Forces 13 101 9 [1,0,3,0,5,0,6,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step34293 : Forces 13 101 9 [1,8,3,0,5,0,6,0,4,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34294 : Forces 13 101 9 [1,0,3,8,5,0,6,0,4,0,7,2] [] Required := by
  refine priced 10000 [(263,p 0x193149325a0e4c831439881cc3162882),(263,p 0xc98a493250726398a18c4122082),(263,p 0x64c52499283911cc5122082),(790,p 0x64b52499283911cc5122082)] ?_
  decide +kernel

theorem step132820 : Forces 13 101 11 [1,0,3,0,5,8,6,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132821 : Forces 13 101 11 [1,10,3,0,5,8,6,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step132822 : Forces 13 101 11 [1,0,3,10,5,8,6,0,4,0,7,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step132823 : Forces 13 101 11 [1,0,3,0,5,8,6,10,4,0,7,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step132824 : Forces 13 101 11 [1,0,3,0,5,8,6,0,4,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step73397 : Forces 13 101 10 [1,0,3,0,5,8,6,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step132820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132821⟩, True.intro⟩, step132822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132823⟩, True.intro⟩, step132824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34295 : Forces 13 101 9 [1,0,3,0,5,8,6,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step73397
  decide +kernel

theorem step34296 : Forces 13 101 9 [1,0,3,0,5,0,6,8,4,0,7,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628d1883162882),(1,p 0x19314918a40a51c990628d1883162882),(1,p 0x18c60e1882)] ?_
  decide +kernel

theorem step34297 : Forces 13 101 9 [1,0,3,0,5,0,6,0,4,8,7,2] [] Required := by
  refine priced 10000 [(208,p 0x64a41c78e628d1883162882),(417,p 0x54941c78e628d14830e1882),(833,p 0x54941c78e628b14830e1882),(417,p 0x4c841c78e628b14830e1882),(417,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step15271 : Forces 13 101 8 [1,0,3,0,5,0,6,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step34292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34293⟩, True.intro⟩, step34294⟩, True.intro⟩, step34295⟩, True.intro⟩, step34296⟩, True.intro⟩, step34297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7040 : Forces 13 101 7 [1,0,3,0,5,0,6,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step15265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15266⟩, True.intro⟩, step15267⟩, True.intro⟩, step15268⟩, True.intro⟩, step15269⟩, True.intro⟩, step15270⟩, step15271⟩, True.intro⟩
  decide +kernel

theorem step7041 : Forces 13 101 7 [1,0,3,0,5,0,0,6,4,0,0,2] [] Required := by
  refine priced 10002 [(645,p 0xcb2629231482a992628f1883162882),(323,p 0xcb2629231482a990628d1483162882),(322,p 0x32529418c60e1882)] ?_
  decide +kernel

theorem step7042 : Forces 13 101 7 [1,0,3,0,5,0,0,0,4,6,0,2] [] Required := by
  refine priced 10002 [(131,p 0xc98b50c5a4caea94628f1c831a3082),(185,p 0xc98b50c5a4caaa92628f1c831a3082),(703,p 0xc98b50c5a4aa678e628b1483122082),(453,p 0xc98b50c5a4aa278e628b10830e1882),(101,p 0x18b5933cf18c50e1882),(102,p 0x18b5913cd18c50e1882)] ?_
  decide +kernel

theorem step15272 : Forces 13 101 8 [1,0,3,0,5,0,0,0,4,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step15273 : Forces 13 101 8 [1,7,3,0,5,0,0,0,4,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15274 : Forces 13 101 8 [1,0,3,7,5,0,0,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step73398 : Forces 13 101 10 [1,0,3,0,5,7,0,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step73399 : Forces 13 101 10 [1,9,3,0,5,7,0,0,4,0,6,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step73400 : Forces 13 101 10 [1,0,3,9,5,7,0,0,4,0,6,2] [] Required := by
  refine collision 2 4 4 6 12 ?_
  decide +kernel

theorem step132825 : Forces 13 101 11 [1,0,3,0,5,7,9,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step438161 : Forces 13 101 16 [1,10,3,0,5,7,9,0,4,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step438162 : Forces 13 101 16 [1,10,3,15,5,7,9,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step449815 : Forces 13 101 18 [1,10,3,0,5,7,9,15,4,0,6,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449816 : Forces 13 101 18 [1,10,3,17,5,7,9,15,4,0,6,2] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step449817 : Forces 13 101 18 [1,10,3,0,5,7,9,15,4,17,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step446437 : Forces 13 101 17 [1,10,3,0,5,7,9,15,4,0,6,2] [] Required := by
  refine splitGap ?_ step449815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438163 : Forces 13 101 16 [1,10,3,0,5,7,9,15,4,0,6,2] [] Required := by
  refine advance 5 7 ?_ step446437
  decide +kernel

theorem step438164 : Forces 13 101 16 [1,10,3,0,5,7,9,0,4,15,6,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step417490 : Forces 13 101 15 [1,10,3,0,5,7,9,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step438161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438163⟩, True.intro⟩, step438164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376138 : Forces 13 101 14 [1,10,3,0,5,7,9,0,4,0,6,2] [] Required := by
  refine advance 0 3 ?_ step417490
  decide +kernel

theorem step301477 : Forces 13 101 13 [1,10,3,0,5,7,9,0,4,0,6,2] [] Required := by
  refine advance 1 3 ?_ step376138
  decide +kernel

theorem step209185 : Forces 13 101 12 [1,10,3,0,5,7,9,0,4,0,6,2] [] Required := by
  refine advance 4 6 ?_ step301477
  decide +kernel

theorem step132826 : Forces 13 101 11 [1,10,3,0,5,7,9,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step209185
  decide +kernel

theorem step132827 : Forces 13 101 11 [1,0,3,10,5,7,9,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132828 : Forces 13 101 11 [1,0,3,0,5,7,9,10,4,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a40d1883122082)] ?_
  decide +kernel

theorem step132829 : Forces 13 101 11 [1,0,3,0,5,7,9,0,4,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step73401 : Forces 13 101 10 [1,0,3,0,5,7,9,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step132825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132826⟩, True.intro⟩, step132827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132828⟩, True.intro⟩, step132829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73402 : Forces 13 101 10 [1,0,3,0,5,7,0,9,4,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0x19314918a41324e612728d1883162882),(357,p 0x19314918a41324e610728d1883122082),(179,p 0x14a50f1ce60e1882),(179,p 0x52941ce70e1882),(178,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73403 : Forces 13 101 10 [1,0,3,0,5,7,0,0,4,9,6,2] [] Required := by
  refine priced 10000 [(833,p 0x55320e60e728d14830e1882),(278,p 0x4d11ce60e728d14830e1882),(278,p 0x4d11ce60e728b14830e1882),(555,p 0x4cf1ce60e728b14830e1882),(556,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step34298 : Forces 13 101 9 [1,0,3,0,5,7,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step73398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73399⟩, True.intro⟩, step73400⟩, True.intro⟩, True.intro⟩, step73401⟩, step73402⟩, True.intro⟩, step73403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15275 : Forces 13 101 8 [1,0,3,0,5,7,0,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34298
  decide +kernel

theorem step73404 : Forces 13 101 10 [1,0,3,0,5,0,7,0,4,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step209186 : Forces 13 101 12 [1,9,3,0,5,0,7,0,4,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step209187 : Forces 13 101 12 [1,9,3,11,5,0,7,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step417491 : Forces 13 101 15 [1,9,3,0,5,11,7,0,4,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417492 : Forces 13 101 15 [1,9,3,14,5,11,7,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step417493 : Forces 13 101 15 [1,9,3,0,5,11,7,14,4,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step417494 : Forces 13 101 15 [1,9,3,0,5,11,7,0,4,14,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step376139 : Forces 13 101 14 [1,9,3,0,5,11,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step417491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417492⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417493⟩, True.intro⟩, step417494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301478 : Forces 13 101 13 [1,9,3,0,5,11,7,0,4,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376139
  decide +kernel

theorem step209188 : Forces 13 101 12 [1,9,3,0,5,11,7,0,4,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301478
  decide +kernel

theorem step417495 : Forces 13 101 15 [1,9,3,0,5,0,7,11,4,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step417496 : Forces 13 101 15 [1,9,3,14,5,0,7,11,4,0,6,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step446438 : Forces 13 101 17 [1,9,3,0,5,14,7,11,4,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446439 : Forces 13 101 17 [1,9,3,16,5,14,7,11,4,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step446440 : Forces 13 101 17 [1,9,3,0,5,14,7,11,4,16,6,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step438165 : Forces 13 101 16 [1,9,3,0,5,14,7,11,4,0,6,2] [] Required := by
  refine splitGap ?_ step446438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417497 : Forces 13 101 15 [1,9,3,0,5,14,7,11,4,0,6,2] [] Required := by
  refine advance 7 9 ?_ step438165
  decide +kernel

theorem step417498 : Forces 13 101 15 [1,9,3,0,5,0,7,11,4,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step376140 : Forces 13 101 14 [1,9,3,0,5,0,7,11,4,0,6,2] [] Required := by
  refine splitGap ?_ step417495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417496⟩, True.intro⟩, step417497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301479 : Forces 13 101 13 [1,9,3,0,5,0,7,11,4,0,6,2] [] Required := by
  refine advance 0 3 ?_ step376140
  decide +kernel

theorem step209189 : Forces 13 101 12 [1,9,3,0,5,0,7,11,4,0,6,2] [] Required := by
  refine advance 1 3 ?_ step301479
  decide +kernel

theorem step209190 : Forces 13 101 12 [1,9,3,0,5,0,7,0,4,11,6,2] [] Required := by
  refine priced 10002 [(312,p 0x2a4a0e3c731458a41842082102),(313,p 0x26420e3c731458a41842082102),(313,p 0x26420e3c631458a41842082102),(2187,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step132830 : Forces 13 101 11 [1,9,3,0,5,0,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step209186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209187⟩, True.intro⟩, step209188⟩, True.intro⟩, step209189⟩, True.intro⟩, step209190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73405 : Forces 13 101 10 [1,9,3,0,5,0,7,0,4,0,6,2] [] Required := by
  refine advance 0 2 ?_ step132830
  decide +kernel

theorem step73406 : Forces 13 101 10 [1,0,3,9,5,0,7,0,4,0,6,2] [] Required := by
  refine priced 10000 [(383,p 0x19314932620e4c831439881cc3162882),(367,p 0x1931492a4a0e4c831439881cc3162882),(83,p 0xc98a493250722398a18c4162882),(334,p 0x64c524992838f18c5162882),(83,p 0x64a524992838f18c5162882)] ?_
  decide +kernel

theorem step132831 : Forces 13 101 11 [1,0,3,0,5,9,7,0,4,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step132832 : Forces 13 101 11 [1,10,3,0,5,9,7,0,4,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step132833 : Forces 13 101 11 [1,0,3,10,5,9,7,0,4,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step132834 : Forces 13 101 11 [1,0,3,0,5,9,7,10,4,0,6,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step132835 : Forces 13 101 11 [1,0,3,0,5,9,7,0,4,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step73407 : Forces 13 101 10 [1,0,3,0,5,9,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step132831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step132832⟩, True.intro⟩, step132833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132834⟩, True.intro⟩, step132835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73408 : Forces 13 101 10 [1,0,3,0,5,0,7,9,4,0,6,2] [] Required := by
  refine priced 10000 [(55,p 0x19314918a40c51ca9262932483224082),(769,p 0x19314918a40c51c992628f1883162882),(55,p 0xa52888e628b1483122082),(1374,p 0xa1082)] ?_
  decide +kernel

theorem step73409 : Forces 13 101 10 [1,0,3,0,5,0,7,0,4,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step34299 : Forces 13 101 9 [1,0,3,0,5,0,7,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step73404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73405⟩, True.intro⟩, step73406⟩, True.intro⟩, step73407⟩, True.intro⟩, step73408⟩, True.intro⟩, step73409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15276 : Forces 13 101 8 [1,0,3,0,5,0,7,0,4,0,6,2] [] Required := by
  refine advance 10 12 ?_ step34299
  decide +kernel

theorem step15277 : Forces 13 101 8 [1,0,3,0,5,0,0,7,4,0,6,2] [] Required := by
  refine priced 10000 [(588,p 0x32629231482e992628d1883162882),(392,p 0x326292314826990628d1883162882),(196,p 0x79a318a10840e1882),(197,p 0xf18c60e1882),(294,p 0xa1082)] ?_
  decide +kernel

theorem step15278 : Forces 13 101 8 [1,0,3,0,5,0,0,0,4,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x9a278c628b14830e1882),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step7043 : Forces 13 101 7 [1,0,3,0,5,0,0,0,4,0,6,2] [] Required := by
  refine splitGap ?_ step15272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15273⟩, True.intro⟩, step15274⟩, True.intro⟩, step15275⟩, step15276⟩, step15277⟩, True.intro⟩, step15278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2836 : Forces 13 101 6 [1,0,3,0,5,0,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step7036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7037⟩, True.intro⟩, step7038⟩, True.intro⟩, step7039⟩, step7040⟩, step7041⟩, True.intro⟩, step7042⟩, step7043⟩, True.intro⟩
  decide +kernel

end Pure13L101
