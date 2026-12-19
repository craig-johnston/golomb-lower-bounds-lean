import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37507 : Forces 13 101 9 [1,0,5,0,0,3,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step139186 : Forces 13 101 11 [1,8,5,0,0,3,0,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step216223 : Forces 13 101 12 [1,8,5,10,0,3,0,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step216224 : Forces 13 101 12 [1,8,5,10,11,3,0,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step216225 : Forces 13 101 12 [1,8,5,10,0,3,11,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step308959 : Forces 13 101 13 [1,8,5,10,0,3,0,7,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308960 : Forces 13 101 13 [1,8,5,10,12,3,0,7,11,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step308961 : Forces 13 101 13 [1,8,5,10,0,3,12,7,11,0,4,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step308962 : Forces 13 101 13 [1,8,5,10,0,3,0,7,11,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step216226 : Forces 13 101 12 [1,8,5,10,0,3,0,7,11,0,4,2] [] Required := by
  refine splitGap ?_ step308959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308960⟩, True.intro⟩, step308961⟩, True.intro⟩, True.intro⟩, step308962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216227 : Forces 13 101 12 [1,8,5,10,0,3,0,7,0,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step139187 : Forces 13 101 11 [1,8,5,10,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step216223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216224⟩, True.intro⟩, step216225⟩, True.intro⟩, step216226⟩, step216227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139188 : Forces 13 101 11 [1,8,5,0,10,3,0,7,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step139189 : Forces 13 101 11 [1,8,5,0,0,3,10,7,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step216228 : Forces 13 101 12 [1,8,5,0,0,3,0,7,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step308963 : Forces 13 101 13 [1,8,5,11,0,3,0,7,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308964 : Forces 13 101 13 [1,8,5,11,12,3,0,7,10,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step308965 : Forces 13 101 13 [1,8,5,11,0,3,12,7,10,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xc528314a),(1,p 0xa528314a)] ?_
  decide +kernel

theorem step308966 : Forces 13 101 13 [1,8,5,11,0,3,0,7,10,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216229 : Forces 13 101 12 [1,8,5,11,0,3,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step308963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308964⟩, True.intro⟩, step308965⟩, True.intro⟩, True.intro⟩, step308966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216230 : Forces 13 101 12 [1,8,5,0,11,3,0,7,10,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step216231 : Forces 13 101 12 [1,8,5,0,0,3,11,7,10,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step216232 : Forces 13 101 12 [1,8,5,0,0,3,0,7,10,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step139190 : Forces 13 101 11 [1,8,5,0,0,3,0,7,10,0,4,2] [] Required := by
  refine splitGap ?_ step216228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216229⟩, step216230⟩, True.intro⟩, step216231⟩, True.intro⟩, True.intro⟩, step216232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139191 : Forces 13 101 11 [1,8,5,0,0,3,0,7,0,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step78909 : Forces 13 101 10 [1,8,5,0,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step139186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139187⟩, step139188⟩, True.intro⟩, step139189⟩, True.intro⟩, step139190⟩, step139191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37508 : Forces 13 101 9 [1,8,5,0,0,3,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step78909
  decide +kernel

theorem step78910 : Forces 13 101 10 [1,0,5,8,0,3,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step78911 : Forces 13 101 10 [1,9,5,8,0,3,0,7,0,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x65525282241cc3462902946),(1,p 0x32a92941120e61a2948),(2,p 0x4a52)] ?_
  decide +kernel

theorem step78912 : Forces 13 101 10 [1,0,5,8,9,3,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step139192 : Forces 13 101 11 [1,0,5,8,0,3,9,7,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step139193 : Forces 13 101 11 [1,10,5,8,0,3,9,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step139194 : Forces 13 101 11 [1,0,5,8,10,3,9,7,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step139195 : Forces 13 101 11 [1,0,5,8,0,3,9,7,10,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step139196 : Forces 13 101 11 [1,0,5,8,0,3,9,7,0,10,4,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step78913 : Forces 13 101 10 [1,0,5,8,0,3,9,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step139192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139193⟩, True.intro⟩, True.intro⟩, step139194⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139195⟩, step139196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78914 : Forces 13 101 10 [1,0,5,8,0,3,0,7,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step78915 : Forces 13 101 10 [1,0,5,8,0,3,0,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step37509 : Forces 13 101 9 [1,0,5,8,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step78910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78911⟩, True.intro⟩, True.intro⟩, step78912⟩, True.intro⟩, step78913⟩, True.intro⟩, step78914⟩, step78915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78916 : Forces 13 101 10 [1,0,5,0,8,3,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step308967 : Forces 13 101 13 [1,9,5,0,8,3,0,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308968 : Forces 13 101 13 [1,9,5,12,8,3,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step308969 : Forces 13 101 13 [1,9,5,0,8,3,12,7,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step380953 : Forces 13 101 14 [1,9,5,0,8,3,0,7,12,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380954 : Forces 13 101 14 [1,9,5,13,8,3,0,7,12,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450004 : Forces 13 101 18 [1,9,5,0,8,3,13,7,12,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450005 : Forces 13 101 18 [1,9,5,17,8,3,13,7,12,0,4,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step450006 : Forces 13 101 18 [1,9,5,0,8,3,13,7,12,17,4,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step447236 : Forces 13 101 17 [1,9,5,0,8,3,13,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step450004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439453 : Forces 13 101 16 [1,9,5,0,8,3,13,7,12,0,4,2] [] Required := by
  refine advance 5 7 ?_ step447236
  decide +kernel

theorem step420470 : Forces 13 101 15 [1,9,5,0,8,3,13,7,12,0,4,2] [] Required := by
  refine advance 0 3 ?_ step439453
  decide +kernel

theorem step380955 : Forces 13 101 14 [1,9,5,0,8,3,13,7,12,0,4,2] [] Required := by
  refine advance 1 3 ?_ step420470
  decide +kernel

theorem step380956 : Forces 13 101 14 [1,9,5,0,8,3,0,7,12,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step308970 : Forces 13 101 13 [1,9,5,0,8,3,0,7,12,0,4,2] [] Required := by
  refine splitGap ?_ step380953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380954⟩, True.intro⟩, True.intro⟩, step380955⟩, True.intro⟩, True.intro⟩, step380956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380957 : Forces 13 101 14 [1,9,5,0,8,3,0,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380958 : Forces 13 101 14 [1,9,5,13,8,3,0,7,0,12,4,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step380959 : Forces 13 101 14 [1,9,5,0,8,3,13,7,0,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step450007 : Forces 13 101 18 [1,9,5,0,8,3,0,7,13,12,4,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step450008 : Forces 13 101 18 [1,9,5,17,8,3,0,7,13,12,4,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step450009 : Forces 13 101 18 [1,9,5,0,8,3,17,7,13,12,4,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step447237 : Forces 13 101 17 [1,9,5,0,8,3,0,7,13,12,4,2] [] Required := by
  refine splitGap ?_ step450007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450008⟩, True.intro⟩, True.intro⟩, step450009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439454 : Forces 13 101 16 [1,9,5,0,8,3,0,7,13,12,4,2] [] Required := by
  refine advance 9 11 ?_ step447237
  decide +kernel

theorem step420471 : Forces 13 101 15 [1,9,5,0,8,3,0,7,13,12,4,2] [] Required := by
  refine advance 0 3 ?_ step439454
  decide +kernel

theorem step380960 : Forces 13 101 14 [1,9,5,0,8,3,0,7,13,12,4,2] [] Required := by
  refine advance 1 3 ?_ step420471
  decide +kernel

theorem step308971 : Forces 13 101 13 [1,9,5,0,8,3,0,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step380957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380958⟩, True.intro⟩, True.intro⟩, step380959⟩, True.intro⟩, step380960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216233 : Forces 13 101 12 [1,9,5,0,8,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step308967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308968⟩, True.intro⟩, True.intro⟩, step308969⟩, True.intro⟩, step308970⟩, step308971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139197 : Forces 13 101 11 [1,9,5,0,8,3,0,7,0,0,4,2] [] Required := by
  refine advance 4 6 ?_ step216233
  decide +kernel

theorem step78917 : Forces 13 101 10 [1,9,5,0,8,3,0,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139197
  decide +kernel

theorem step78918 : Forces 13 101 10 [1,0,5,9,8,3,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step78919 : Forces 13 101 10 [1,0,5,0,8,3,9,7,0,0,4,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0624e312614929320831e3882),(357,p 0x653252812938b10830e1882),(1072,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step139198 : Forces 13 101 11 [1,0,5,0,8,3,0,7,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step139199 : Forces 13 101 11 [1,10,5,0,8,3,0,7,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step139200 : Forces 13 101 11 [1,0,5,10,8,3,0,7,9,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step139201 : Forces 13 101 11 [1,0,5,0,8,3,10,7,9,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x326292314814a3911c831a3082),(735,p 0xc98a48d14830e1882),(1030,p 0xc94a48d10830e1882),(735,p 0xa1082)] ?_
  decide +kernel

theorem step139202 : Forces 13 101 11 [1,0,5,0,8,3,0,7,9,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step78920 : Forces 13 101 10 [1,0,5,0,8,3,0,7,9,0,4,2] [] Required := by
  refine splitGap ?_ step139198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139199⟩, True.intro⟩, step139200⟩, True.intro⟩, True.intro⟩, step139201⟩, True.intro⟩, True.intro⟩, step139202⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139203 : Forces 13 101 11 [1,0,5,0,8,3,0,7,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step139204 : Forces 13 101 11 [1,10,5,0,8,3,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step139205 : Forces 13 101 11 [1,0,5,10,8,3,0,7,0,9,4,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step139206 : Forces 13 101 11 [1,0,5,0,8,3,10,7,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step139207 : Forces 13 101 11 [1,0,5,0,8,3,0,7,10,9,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step78921 : Forces 13 101 10 [1,0,5,0,8,3,0,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step139203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139204⟩, True.intro⟩, step139205⟩, True.intro⟩, True.intro⟩, step139206⟩, True.intro⟩, step139207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37510 : Forces 13 101 9 [1,0,5,0,8,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step78916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78917⟩, True.intro⟩, step78918⟩, True.intro⟩, True.intro⟩, step78919⟩, True.intro⟩, step78920⟩, step78921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37511 : Forces 13 101 9 [1,0,5,0,0,3,8,7,0,0,4,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c624c4d120831a3082),(833,p 0xca64a5034910830e1882),(625,p 0xba64a5034910830e1882)] ?_
  decide +kernel

theorem step78922 : Forces 13 101 10 [1,0,5,0,0,3,0,7,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step78923 : Forces 13 101 10 [1,9,5,0,0,3,0,7,8,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step78924 : Forces 13 101 10 [1,0,5,9,0,3,0,7,8,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step139208 : Forces 13 101 11 [1,0,5,0,9,3,0,7,8,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step139209 : Forces 13 101 11 [1,10,5,0,9,3,0,7,8,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step139210 : Forces 13 101 11 [1,0,5,10,9,3,0,7,8,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step139211 : Forces 13 101 11 [1,0,5,0,9,3,10,7,8,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x326292314814a3911c831a3082),(735,p 0xc98a48d14830e1882),(1030,p 0xc94a48d10830e1882),(735,p 0xa1082)] ?_
  decide +kernel

theorem step139212 : Forces 13 101 11 [1,0,5,0,9,3,0,7,8,10,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step78925 : Forces 13 101 10 [1,0,5,0,9,3,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step139208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139209⟩, True.intro⟩, step139210⟩, True.intro⟩, True.intro⟩, step139211⟩, True.intro⟩, True.intro⟩, step139212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78926 : Forces 13 101 10 [1,0,5,0,0,3,9,7,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c524629044d1883122082),(1,p 0x529434910830e1882)] ?_
  decide +kernel

theorem step78927 : Forces 13 101 10 [1,0,5,0,0,3,0,7,8,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step37512 : Forces 13 101 9 [1,0,5,0,0,3,0,7,8,0,4,2] [] Required := by
  refine splitGap ?_ step78922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78923⟩, True.intro⟩, step78924⟩, step78925⟩, True.intro⟩, step78926⟩, True.intro⟩, True.intro⟩, step78927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78928 : Forces 13 101 10 [1,0,5,0,0,3,0,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78929 : Forces 13 101 10 [1,9,5,0,0,3,0,7,0,8,4,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step78930 : Forces 13 101 10 [1,0,5,9,0,3,0,7,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step78931 : Forces 13 101 10 [1,0,5,0,9,3,0,7,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step78932 : Forces 13 101 10 [1,0,5,0,0,3,9,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step78933 : Forces 13 101 10 [1,0,5,0,0,3,0,7,9,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0x2e51cc4d120831a3082),(104,p 0x2e51cc4cf1c831a3082),(48,p 0x2e51cc44f1c831a3082),(19,p 0x2e41cc44f1c83162882),(200,p 0x2e41cc44d1883162882),(219,p 0x2a41cc44d1883162882),(19,p 0x2241cc3cd1483162882),(95,p 0x2241cc3cb1483122082),(19,p 0x2241cc34b1483122082),(915,p 0x2239cc34910830e1882)] ?_
  decide +kernel

theorem step37513 : Forces 13 101 9 [1,0,5,0,0,3,0,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step78928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78929⟩, True.intro⟩, step78930⟩, step78931⟩, True.intro⟩, step78932⟩, True.intro⟩, step78933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16855 : Forces 13 101 8 [1,0,5,0,0,3,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step37507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37508⟩, True.intro⟩, step37509⟩, step37510⟩, True.intro⟩, step37511⟩, True.intro⟩, step37512⟩, step37513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37514 : Forces 13 101 9 [1,0,5,0,0,3,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step139213 : Forces 13 101 11 [1,8,5,0,0,3,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step216234 : Forces 13 101 12 [1,8,5,10,0,3,0,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step216235 : Forces 13 101 12 [1,8,5,10,11,3,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step216236 : Forces 13 101 12 [1,8,5,10,0,3,11,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step308972 : Forces 13 101 13 [1,8,5,10,0,3,0,11,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308973 : Forces 13 101 13 [1,8,5,10,12,3,0,11,7,0,4,2] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step308974 : Forces 13 101 13 [1,8,5,10,0,3,12,11,7,0,4,2] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step308975 : Forces 13 101 13 [1,8,5,10,0,3,0,11,7,12,4,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step216237 : Forces 13 101 12 [1,8,5,10,0,3,0,11,7,0,4,2] [] Required := by
  refine splitGap ?_ step308972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308973⟩, True.intro⟩, step308974⟩, True.intro⟩, True.intro⟩, step308975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216238 : Forces 13 101 12 [1,8,5,10,0,3,0,0,7,11,4,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step139214 : Forces 13 101 11 [1,8,5,10,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step216234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step216235⟩, True.intro⟩, step216236⟩, step216237⟩, True.intro⟩, step216238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139215 : Forces 13 101 11 [1,8,5,0,10,3,0,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step139216 : Forces 13 101 11 [1,8,5,0,0,3,10,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step216239 : Forces 13 101 12 [1,8,5,0,0,3,0,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step308976 : Forces 13 101 13 [1,8,5,11,0,3,0,10,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308977 : Forces 13 101 13 [1,8,5,11,12,3,0,10,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step308978 : Forces 13 101 13 [1,8,5,11,0,3,12,10,7,0,4,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step308979 : Forces 13 101 13 [1,8,5,11,0,3,0,10,7,12,4,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step216240 : Forces 13 101 12 [1,8,5,11,0,3,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step308976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308977⟩, True.intro⟩, step308978⟩, True.intro⟩, True.intro⟩, step308979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step216241 : Forces 13 101 12 [1,8,5,0,11,3,0,10,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step216242 : Forces 13 101 12 [1,8,5,0,0,3,11,10,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step216243 : Forces 13 101 12 [1,8,5,0,0,3,0,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step139217 : Forces 13 101 11 [1,8,5,0,0,3,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step216239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step216240⟩, step216241⟩, True.intro⟩, step216242⟩, True.intro⟩, True.intro⟩, step216243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139218 : Forces 13 101 11 [1,8,5,0,0,3,0,0,7,10,4,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step78934 : Forces 13 101 10 [1,8,5,0,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step139213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step139214⟩, step139215⟩, True.intro⟩, step139216⟩, step139217⟩, True.intro⟩, step139218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37515 : Forces 13 101 9 [1,8,5,0,0,3,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step78934
  decide +kernel

theorem step37516 : Forces 13 101 9 [1,0,5,8,0,3,0,0,7,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x32629255324e61e314818a3122082),(1,p 0x3262924d324e61a314818a3122082)] ?_
  decide +kernel

theorem step78935 : Forces 13 101 10 [1,0,5,0,8,3,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step308980 : Forces 13 101 13 [1,9,5,0,8,3,0,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step308981 : Forces 13 101 13 [1,9,5,12,8,3,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step308982 : Forces 13 101 13 [1,9,5,0,8,3,12,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step380961 : Forces 13 101 14 [1,9,5,0,8,3,0,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step380962 : Forces 13 101 14 [1,9,5,13,8,3,0,12,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step450010 : Forces 13 101 18 [1,9,5,0,8,3,13,12,7,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450011 : Forces 13 101 18 [1,9,5,17,8,3,13,12,7,0,4,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step450012 : Forces 13 101 18 [1,9,5,0,8,3,13,12,7,17,4,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step447238 : Forces 13 101 17 [1,9,5,0,8,3,13,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step450010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439455 : Forces 13 101 16 [1,9,5,0,8,3,13,12,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step447238
  decide +kernel

theorem step420472 : Forces 13 101 15 [1,9,5,0,8,3,13,12,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step439455
  decide +kernel

theorem step380963 : Forces 13 101 14 [1,9,5,0,8,3,13,12,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step420472
  decide +kernel

theorem step380964 : Forces 13 101 14 [1,9,5,0,8,3,0,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step308983 : Forces 13 101 13 [1,9,5,0,8,3,0,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step380961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380962⟩, True.intro⟩, True.intro⟩, step380963⟩, True.intro⟩, True.intro⟩, step380964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308984 : Forces 13 101 13 [1,9,5,0,8,3,0,0,7,12,4,2] [] Required := by
  refine priced 4 [(1,p 0x4cf1ce6162106),(1,p 0x133c73982108)] ?_
  decide +kernel

theorem step216244 : Forces 13 101 12 [1,9,5,0,8,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step308980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308981⟩, True.intro⟩, True.intro⟩, step308982⟩, step308983⟩, True.intro⟩, step308984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139219 : Forces 13 101 11 [1,9,5,0,8,3,0,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step216244
  decide +kernel

theorem step78936 : Forces 13 101 10 [1,9,5,0,8,3,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139219
  decide +kernel

theorem step78937 : Forces 13 101 10 [1,0,5,9,8,3,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step139220 : Forces 13 101 11 [1,0,5,0,8,3,9,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step139221 : Forces 13 101 11 [1,10,5,0,8,3,9,0,7,0,4,2] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step139222 : Forces 13 101 11 [1,0,5,10,8,3,9,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step139223 : Forces 13 101 11 [1,0,5,0,8,3,9,10,7,0,4,2] [] Required := by
  refine priced 10000 [(147,p 0x326292314814a3911c831a3082),(735,p 0xc98a48d14830e1882),(1030,p 0xc94a48d10830e1882),(735,p 0xa1082)] ?_
  decide +kernel

theorem step139224 : Forces 13 101 11 [1,0,5,0,8,3,9,0,7,10,4,2] [] Required := by
  refine priced 50 [(2,p 0x15250712830f1883122082),(3,p 0x13250710830d1083122082),(1,p 0x13250710830b10830e1882),(3,p 0x13210710830b10830e1882),(1,p 0x13210710830910830e1882)] ?_
  decide +kernel

theorem step78938 : Forces 13 101 10 [1,0,5,0,8,3,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step139220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139221⟩, True.intro⟩, step139222⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139223⟩, True.intro⟩, step139224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139225 : Forces 13 101 11 [1,0,5,0,8,3,0,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step139226 : Forces 13 101 11 [1,10,5,0,8,3,0,9,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step139227 : Forces 13 101 11 [1,0,5,10,8,3,0,9,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step139228 : Forces 13 101 11 [1,0,5,0,8,3,10,9,7,0,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step139229 : Forces 13 101 11 [1,0,5,0,8,3,0,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step78939 : Forces 13 101 10 [1,0,5,0,8,3,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step139225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139226⟩, True.intro⟩, step139227⟩, True.intro⟩, True.intro⟩, step139228⟩, True.intro⟩, True.intro⟩, step139229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78940 : Forces 13 101 10 [1,0,5,0,8,3,0,0,7,9,4,2] [] Required := by
  refine priced 10001 [(833,p 0x5d120e60e728d14830e1882),(834,p 0x4d11ce60e728d14830e1882),(833,p 0x9a239cc14840e1882)] ?_
  decide +kernel

theorem step37517 : Forces 13 101 9 [1,0,5,0,8,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step78935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78936⟩, True.intro⟩, step78937⟩, True.intro⟩, True.intro⟩, step78938⟩, step78939⟩, True.intro⟩, step78940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78941 : Forces 13 101 10 [1,0,5,0,0,3,8,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step308985 : Forces 13 101 13 [1,9,5,0,0,3,8,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308986 : Forces 13 101 13 [1,9,5,12,0,3,8,0,7,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step308987 : Forces 13 101 13 [1,9,5,0,12,3,8,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step380965 : Forces 13 101 14 [1,9,5,0,0,3,8,12,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step380966 : Forces 13 101 14 [1,9,5,13,0,3,8,12,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step450013 : Forces 13 101 18 [1,9,5,0,13,3,8,12,7,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450014 : Forces 13 101 18 [1,9,5,17,13,3,8,12,7,0,4,2] [] Required := by
  refine collision 3 5 5 9 30 ?_
  decide +kernel

theorem step450015 : Forces 13 101 18 [1,9,5,0,13,3,8,12,7,17,4,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step447239 : Forces 13 101 17 [1,9,5,0,13,3,8,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step450013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439456 : Forces 13 101 16 [1,9,5,0,13,3,8,12,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step447239
  decide +kernel

theorem step420473 : Forces 13 101 15 [1,9,5,0,13,3,8,12,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step439456
  decide +kernel

theorem step380967 : Forces 13 101 14 [1,9,5,0,13,3,8,12,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step420473
  decide +kernel

theorem step380968 : Forces 13 101 14 [1,9,5,0,0,3,8,12,7,13,4,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step308988 : Forces 13 101 13 [1,9,5,0,0,3,8,12,7,0,4,2] [] Required := by
  refine splitGap ?_ step380965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380966⟩, step380967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308989 : Forces 13 101 13 [1,9,5,0,0,3,8,0,7,12,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x264a0e25061e68a41842082102),(741,p 0x99083884187922106),(370,p 0x84207922106)] ?_
  decide +kernel

theorem step216245 : Forces 13 101 12 [1,9,5,0,0,3,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step308985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308986⟩, step308987⟩, True.intro⟩, True.intro⟩, step308988⟩, True.intro⟩, step308989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139230 : Forces 13 101 11 [1,9,5,0,0,3,8,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step216245
  decide +kernel

theorem step78942 : Forces 13 101 10 [1,9,5,0,0,3,8,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step139230
  decide +kernel

theorem step78943 : Forces 13 101 10 [1,0,5,9,0,3,8,0,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step139231 : Forces 13 101 11 [1,0,5,0,9,3,8,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step139232 : Forces 13 101 11 [1,10,5,0,9,3,8,0,7,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step139233 : Forces 13 101 11 [1,0,5,10,9,3,8,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step139234 : Forces 13 101 11 [1,0,5,0,9,3,8,10,7,0,4,2] [] Required := by
  refine priced 10003 [(667,p 0xc98a48f1883122082),(1000,p 0xc98a48d10830e1882)] ?_
  decide +kernel

theorem step139235 : Forces 13 101 11 [1,0,5,0,9,3,8,0,7,10,4,2] [] Required := by
  refine priced 50 [(2,p 0x15250712830f1883122082),(3,p 0x13250710830d1083122082),(1,p 0x13250710830b10830e1882),(3,p 0x13210710830b10830e1882),(1,p 0x13210710830910830e1882)] ?_
  decide +kernel

theorem step78944 : Forces 13 101 10 [1,0,5,0,9,3,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step139231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139232⟩, True.intro⟩, step139233⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139234⟩, True.intro⟩, step139235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139236 : Forces 13 101 11 [1,0,5,0,0,3,8,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step139237 : Forces 13 101 11 [1,10,5,0,0,3,8,9,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step139238 : Forces 13 101 11 [1,0,5,10,0,3,8,9,7,0,4,2] [] Required := by
  refine priced 10003 [(1429,p 0x32629229481e314818a3122082),(714,p 0xa1082)] ?_
  decide +kernel

theorem step139239 : Forces 13 101 11 [1,0,5,0,10,3,8,9,7,0,4,2] [] Required := by
  refine priced 10007 [(233,p 0xc98a48c520628e314614a29320831e3882),(814,p 0xc98a48d1083122082),(348,p 0xc94a48910830e1882)] ?_
  decide +kernel

theorem step139240 : Forces 13 101 11 [1,0,5,0,0,3,8,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step78945 : Forces 13 101 10 [1,0,5,0,0,3,8,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step139236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139237⟩, True.intro⟩, step139238⟩, step139239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78946 : Forces 13 101 10 [1,0,5,0,0,3,8,0,7,9,4,2] [] Required := by
  refine priced 10002 [(667,p 0x54941c4a0c3cd1483122082),(333,p 0x4c941c420c3cd1083122082),(667,p 0x4c941c420c3cd10830e1882),(333,p 0x42103c910830e1882)] ?_
  decide +kernel

theorem step37518 : Forces 13 101 9 [1,0,5,0,0,3,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step78941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78942⟩, True.intro⟩, step78943⟩, step78944⟩, True.intro⟩, True.intro⟩, step78945⟩, True.intro⟩, step78946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78947 : Forces 13 101 10 [1,0,5,0,0,3,0,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step78948 : Forces 13 101 10 [1,9,5,0,0,3,0,8,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step78949 : Forces 13 101 10 [1,0,5,9,0,3,0,8,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step139241 : Forces 13 101 11 [1,0,5,0,9,3,0,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step139242 : Forces 13 101 11 [1,10,5,0,9,3,0,8,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step139243 : Forces 13 101 11 [1,0,5,10,9,3,0,8,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step139244 : Forces 13 101 11 [1,0,5,0,9,3,10,8,7,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520628e314618a29320831e3882),(371,p 0x19314918a40d1883122082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step139245 : Forces 13 101 11 [1,0,5,0,9,3,0,8,7,10,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step78950 : Forces 13 101 10 [1,0,5,0,9,3,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step139241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139242⟩, True.intro⟩, step139243⟩, True.intro⟩, True.intro⟩, step139244⟩, True.intro⟩, True.intro⟩, step139245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139246 : Forces 13 101 11 [1,0,5,0,0,3,9,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step139247 : Forces 13 101 11 [1,10,5,0,0,3,9,8,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step139248 : Forces 13 101 11 [1,0,5,10,0,3,9,8,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step139249 : Forces 13 101 11 [1,0,5,0,10,3,9,8,7,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c520628e314618a29320831e3882),(371,p 0x19314918a40d1883122082),(1666,p 0xa1082)] ?_
  decide +kernel

theorem step139250 : Forces 13 101 11 [1,0,5,0,0,3,9,8,7,10,4,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step78951 : Forces 13 101 10 [1,0,5,0,0,3,9,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step139246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139247⟩, True.intro⟩, step139248⟩, step139249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78952 : Forces 13 101 10 [1,0,5,0,0,3,0,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step37519 : Forces 13 101 9 [1,0,5,0,0,3,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step78947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78948⟩, True.intro⟩, step78949⟩, step78950⟩, True.intro⟩, step78951⟩, True.intro⟩, True.intro⟩, step78952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37520 : Forces 13 101 9 [1,0,5,0,0,3,0,0,7,8,4,2] [] Required := by
  refine priced 10001 [(143,p 0xcaa51cc44f1c83122082),(571,p 0xaa641cc3cd1883122082),(572,p 0xaa241cc3cd10830e1882),(285,p 0xa9e39cc34910830e1882),(572,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16856 : Forces 13 101 8 [1,0,5,0,0,3,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step37514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37515⟩, True.intro⟩, step37516⟩, step37517⟩, True.intro⟩, step37518⟩, step37519⟩, True.intro⟩, step37520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37521 : Forces 13 101 9 [1,0,5,0,0,3,0,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step37522 : Forces 13 101 9 [1,8,5,0,0,3,0,0,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step37523 : Forces 13 101 9 [1,0,5,8,0,3,0,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step37524 : Forces 13 101 9 [1,0,5,0,8,3,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step37525 : Forces 13 101 9 [1,0,5,0,0,3,8,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step78953 : Forces 13 101 10 [1,0,5,0,0,3,0,8,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step78954 : Forces 13 101 10 [1,9,5,0,0,3,0,8,0,7,4,2] [] Required := by
  refine priced 8 [(1,p 0x2a4a504473986922106),(1,p 0x2a4a503c73986922106),(1,p 0x12948f1ce61a2108),(1,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step139251 : Forces 13 101 11 [1,0,5,9,0,3,0,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step139252 : Forces 13 101 11 [1,10,5,9,0,3,0,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step139253 : Forces 13 101 11 [1,0,5,9,10,3,0,8,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step139254 : Forces 13 101 11 [1,0,5,9,0,3,10,8,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139255 : Forces 13 101 11 [1,0,5,9,0,3,0,8,10,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step78955 : Forces 13 101 10 [1,0,5,9,0,3,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step139251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139252⟩, True.intro⟩, True.intro⟩, step139253⟩, True.intro⟩, step139254⟩, True.intro⟩, step139255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step139256 : Forces 13 101 11 [1,0,5,0,9,3,0,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step139257 : Forces 13 101 11 [1,10,5,0,9,3,0,8,0,7,4,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step139258 : Forces 13 101 11 [1,0,5,10,9,3,0,8,0,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step139259 : Forces 13 101 11 [1,0,5,0,9,3,10,8,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step139260 : Forces 13 101 11 [1,0,5,0,9,3,0,8,10,7,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x1120e60e728d14830e1882),(1666,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step78956 : Forces 13 101 10 [1,0,5,0,9,3,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step139256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step139257⟩, True.intro⟩, step139258⟩, True.intro⟩, True.intro⟩, step139259⟩, True.intro⟩, step139260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78957 : Forces 13 101 10 [1,0,5,0,0,3,9,8,0,7,4,2] [] Required := by
  refine priced 3335 [(139,p 0xc98940c49c624c4d120831a3082),(486,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step78958 : Forces 13 101 10 [1,0,5,0,0,3,0,8,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step37526 : Forces 13 101 9 [1,0,5,0,0,3,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step78953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78954⟩, True.intro⟩, step78955⟩, step78956⟩, True.intro⟩, step78957⟩, True.intro⟩, step78958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37527 : Forces 13 101 9 [1,0,5,0,0,3,0,0,8,7,4,2] [] Required := by
  refine priced 10001 [(143,p 0xcaa51cc44f1c83122082),(571,p 0xaa641cc3cd1883122082),(572,p 0xaa241cc3cd10830e1882),(285,p 0xa9e39cc34910830e1882),(572,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step16857 : Forces 13 101 8 [1,0,5,0,0,3,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step37521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37522⟩, True.intro⟩, step37523⟩, step37524⟩, True.intro⟩, step37525⟩, step37526⟩, step37527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
