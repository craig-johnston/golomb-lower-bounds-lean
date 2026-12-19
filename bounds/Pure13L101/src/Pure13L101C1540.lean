import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step41987 : Forces 13 101 9 [1,0,4,0,0,0,0,6,7,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step41988 : Forces 13 101 9 [1,8,4,0,0,0,0,6,7,0,3,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step86805 : Forces 13 101 10 [1,0,4,8,0,0,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step86806 : Forces 13 101 10 [1,9,4,8,0,0,0,6,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86807 : Forces 13 101 10 [1,0,4,8,9,0,0,6,7,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step148338 : Forces 13 101 11 [1,0,4,8,0,9,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148339 : Forces 13 101 11 [1,10,4,8,0,9,0,6,7,0,3,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f18a40a51852882942),(1,p 0x19314914a41320e61a2948),(6,p 0x739c294a)] ?_
  decide +kernel

theorem step148340 : Forces 13 101 11 [1,0,4,8,10,9,0,6,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step226048 : Forces 13 101 12 [1,0,4,8,0,9,10,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226049 : Forces 13 101 12 [1,11,4,8,0,9,10,6,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step226050 : Forces 13 101 12 [1,0,4,8,11,9,10,6,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step226051 : Forces 13 101 12 [1,0,4,8,0,9,10,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148341 : Forces 13 101 11 [1,0,4,8,0,9,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226049⟩, True.intro⟩, True.intro⟩, step226050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148342 : Forces 13 101 11 [1,0,4,8,0,9,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86808 : Forces 13 101 10 [1,0,4,8,0,9,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148339⟩, True.intro⟩, True.intro⟩, step148340⟩, True.intro⟩, step148341⟩, True.intro⟩, True.intro⟩, step148342⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148343 : Forces 13 101 11 [1,0,4,8,0,0,9,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148344 : Forces 13 101 11 [1,10,4,8,0,0,9,6,7,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step148345 : Forces 13 101 11 [1,0,4,8,10,0,9,6,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step226052 : Forces 13 101 12 [1,0,4,8,0,10,9,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226053 : Forces 13 101 12 [1,11,4,8,0,10,9,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226054 : Forces 13 101 12 [1,0,4,8,11,10,9,6,7,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step226055 : Forces 13 101 12 [1,0,4,8,0,10,9,6,7,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step148346 : Forces 13 101 11 [1,0,4,8,0,10,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226053⟩, True.intro⟩, True.intro⟩, step226054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148347 : Forces 13 101 11 [1,0,4,8,0,0,9,6,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86809 : Forces 13 101 10 [1,0,4,8,0,0,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148344⟩, True.intro⟩, True.intro⟩, step148345⟩, step148346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148347⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86810 : Forces 13 101 10 [1,0,4,8,0,0,0,6,7,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step41989 : Forces 13 101 9 [1,0,4,8,0,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step86805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86806⟩, True.intro⟩, True.intro⟩, step86807⟩, step86808⟩, step86809⟩, True.intro⟩, True.intro⟩, step86810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86811 : Forces 13 101 10 [1,0,4,0,8,0,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step86812 : Forces 13 101 10 [1,9,4,0,8,0,0,6,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86813 : Forces 13 101 10 [1,0,4,9,8,0,0,6,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step148348 : Forces 13 101 11 [1,0,4,0,8,9,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step318947 : Forces 13 101 13 [1,10,4,0,8,9,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318948 : Forces 13 101 13 [1,10,4,12,8,9,0,6,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x64c52462904c939841ca),(741,p 0x32629231482649cc),(2593,p 0x39ce)] ?_
  decide +kernel

theorem step448396 : Forces 13 101 17 [1,10,4,0,8,9,12,6,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450977 : Forces 13 101 20 [1,10,4,16,8,9,12,6,7,0,3,2] [19] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step450978 : Forces 13 101 20 [1,10,4,16,8,9,12,6,7,19,3,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step450818 : Forces 13 101 19 [1,10,4,16,8,9,12,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step450977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450318 : Forces 13 101 18 [1,10,4,16,8,9,12,6,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step450818
  decide +kernel

theorem step448397 : Forces 13 101 17 [1,10,4,16,8,9,12,6,7,0,3,2] [] Required := by
  refine advance 4 6 ?_ step450318
  decide +kernel

theorem step448398 : Forces 13 101 17 [1,10,4,0,8,9,12,6,7,16,3,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step441576 : Forces 13 101 16 [1,10,4,0,8,9,12,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step448396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424642 : Forces 13 101 15 [1,10,4,0,8,9,12,6,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441576
  decide +kernel

theorem step387767 : Forces 13 101 14 [1,10,4,0,8,9,12,6,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424642
  decide +kernel

theorem step318949 : Forces 13 101 13 [1,10,4,0,8,9,12,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387767
  decide +kernel

theorem step318950 : Forces 13 101 13 [1,10,4,0,8,9,0,6,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226056 : Forces 13 101 12 [1,10,4,0,8,9,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step318947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318948⟩, True.intro⟩, True.intro⟩, step318949⟩, True.intro⟩, True.intro⟩, step318950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148349 : Forces 13 101 11 [1,10,4,0,8,9,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226056
  decide +kernel

theorem step148350 : Forces 13 101 11 [1,0,4,10,8,9,0,6,7,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step226057 : Forces 13 101 12 [1,0,4,0,8,9,10,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226058 : Forces 13 101 12 [1,11,4,0,8,9,10,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step226059 : Forces 13 101 12 [1,0,4,11,8,9,10,6,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step226060 : Forces 13 101 12 [1,0,4,0,8,9,10,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148351 : Forces 13 101 11 [1,0,4,0,8,9,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226058⟩, True.intro⟩, step226059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148352 : Forces 13 101 11 [1,0,4,0,8,9,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86814 : Forces 13 101 10 [1,0,4,0,8,9,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148349⟩, True.intro⟩, step148350⟩, True.intro⟩, True.intro⟩, step148351⟩, True.intro⟩, True.intro⟩, step148352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148353 : Forces 13 101 11 [1,0,4,0,8,0,9,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148354 : Forces 13 101 11 [1,10,4,0,8,0,9,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148355 : Forces 13 101 11 [1,0,4,10,8,0,9,6,7,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step226061 : Forces 13 101 12 [1,0,4,0,8,10,9,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226062 : Forces 13 101 12 [1,11,4,0,8,10,9,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226063 : Forces 13 101 12 [1,0,4,11,8,10,9,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step226064 : Forces 13 101 12 [1,0,4,0,8,10,9,6,7,11,3,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step148356 : Forces 13 101 11 [1,0,4,0,8,10,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226062⟩, True.intro⟩, step226063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148357 : Forces 13 101 11 [1,0,4,0,8,0,9,6,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86815 : Forces 13 101 10 [1,0,4,0,8,0,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148354⟩, True.intro⟩, step148355⟩, True.intro⟩, step148356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86816 : Forces 13 101 10 [1,0,4,0,8,0,0,6,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step41990 : Forces 13 101 9 [1,0,4,0,8,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step86811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86812⟩, True.intro⟩, step86813⟩, True.intro⟩, step86814⟩, step86815⟩, True.intro⟩, True.intro⟩, step86816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86817 : Forces 13 101 10 [1,0,4,0,0,8,0,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step86818 : Forces 13 101 10 [1,9,4,0,0,8,0,6,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86819 : Forces 13 101 10 [1,0,4,9,0,8,0,6,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step148358 : Forces 13 101 11 [1,0,4,0,9,8,0,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step318951 : Forces 13 101 13 [1,10,4,0,9,8,0,6,7,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step318952 : Forces 13 101 13 [1,10,4,12,9,8,0,6,7,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x64c52462904c939841ca),(741,p 0x32629231482649cc),(2593,p 0x39ce)] ?_
  decide +kernel

theorem step448399 : Forces 13 101 17 [1,10,4,0,9,8,12,6,7,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448400 : Forces 13 101 17 [1,10,4,16,9,8,12,6,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step448401 : Forces 13 101 17 [1,10,4,0,9,8,12,6,7,16,3,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step441577 : Forces 13 101 16 [1,10,4,0,9,8,12,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step448399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424643 : Forces 13 101 15 [1,10,4,0,9,8,12,6,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441577
  decide +kernel

theorem step387768 : Forces 13 101 14 [1,10,4,0,9,8,12,6,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424643
  decide +kernel

theorem step318953 : Forces 13 101 13 [1,10,4,0,9,8,12,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387768
  decide +kernel

theorem step318954 : Forces 13 101 13 [1,10,4,0,9,8,0,6,7,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226065 : Forces 13 101 12 [1,10,4,0,9,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step318951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318952⟩, True.intro⟩, True.intro⟩, step318953⟩, True.intro⟩, True.intro⟩, step318954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148359 : Forces 13 101 11 [1,10,4,0,9,8,0,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226065
  decide +kernel

theorem step148360 : Forces 13 101 11 [1,0,4,10,9,8,0,6,7,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step226066 : Forces 13 101 12 [1,0,4,0,9,8,10,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226067 : Forces 13 101 12 [1,11,4,0,9,8,10,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step226068 : Forces 13 101 12 [1,0,4,11,9,8,10,6,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step226069 : Forces 13 101 12 [1,0,4,0,9,8,10,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148361 : Forces 13 101 11 [1,0,4,0,9,8,10,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226067⟩, True.intro⟩, step226068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148362 : Forces 13 101 11 [1,0,4,0,9,8,0,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86820 : Forces 13 101 10 [1,0,4,0,9,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148359⟩, True.intro⟩, step148360⟩, True.intro⟩, True.intro⟩, step148361⟩, True.intro⟩, True.intro⟩, step148362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148363 : Forces 13 101 11 [1,0,4,0,0,8,9,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148364 : Forces 13 101 11 [1,10,4,0,0,8,9,6,7,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step226070 : Forces 13 101 12 [1,0,4,10,0,8,9,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226071 : Forces 13 101 12 [1,11,4,10,0,8,9,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226072 : Forces 13 101 12 [1,0,4,10,11,8,9,6,7,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step226073 : Forces 13 101 12 [1,0,4,10,0,8,9,6,7,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148365 : Forces 13 101 11 [1,0,4,10,0,8,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226071⟩, True.intro⟩, True.intro⟩, step226072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226074 : Forces 13 101 12 [1,0,4,0,10,8,9,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226075 : Forces 13 101 12 [1,11,4,0,10,8,9,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226076 : Forces 13 101 12 [1,0,4,11,10,8,9,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step226077 : Forces 13 101 12 [1,0,4,0,10,8,9,6,7,11,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step148366 : Forces 13 101 11 [1,0,4,0,10,8,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226075⟩, True.intro⟩, step226076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148367 : Forces 13 101 11 [1,0,4,0,0,8,9,6,7,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86821 : Forces 13 101 10 [1,0,4,0,0,8,9,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148364⟩, True.intro⟩, step148365⟩, step148366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86822 : Forces 13 101 10 [1,0,4,0,0,8,0,6,7,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step41991 : Forces 13 101 9 [1,0,4,0,0,8,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step86817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86818⟩, True.intro⟩, step86819⟩, step86820⟩, True.intro⟩, step86821⟩, True.intro⟩, True.intro⟩, step86822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86823 : Forces 13 101 10 [1,0,4,0,0,0,8,6,7,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step86824 : Forces 13 101 10 [1,9,4,0,0,0,8,6,7,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86825 : Forces 13 101 10 [1,0,4,9,0,0,8,6,7,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step148368 : Forces 13 101 11 [1,0,4,0,9,0,8,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148369 : Forces 13 101 11 [1,10,4,0,9,0,8,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148370 : Forces 13 101 11 [1,0,4,10,9,0,8,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step226078 : Forces 13 101 12 [1,0,4,0,9,10,8,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450319 : Forces 13 101 18 [1,11,4,0,9,10,8,6,7,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450320 : Forces 13 101 18 [1,11,4,17,9,10,8,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step450321 : Forces 13 101 18 [1,11,4,0,9,10,8,6,7,17,3,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step448402 : Forces 13 101 17 [1,11,4,0,9,10,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step450319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441578 : Forces 13 101 16 [1,11,4,0,9,10,8,6,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448402
  decide +kernel

theorem step424644 : Forces 13 101 15 [1,11,4,0,9,10,8,6,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step441578
  decide +kernel

theorem step387769 : Forces 13 101 14 [1,11,4,0,9,10,8,6,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step424644
  decide +kernel

theorem step318955 : Forces 13 101 13 [1,11,4,0,9,10,8,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387769
  decide +kernel

theorem step226079 : Forces 13 101 12 [1,11,4,0,9,10,8,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step318955
  decide +kernel

theorem step226080 : Forces 13 101 12 [1,0,4,11,9,10,8,6,7,0,3,2] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step226081 : Forces 13 101 12 [1,0,4,0,9,10,8,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step148371 : Forces 13 101 11 [1,0,4,0,9,10,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226079⟩, True.intro⟩, step226080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148372 : Forces 13 101 11 [1,0,4,0,9,0,8,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86826 : Forces 13 101 10 [1,0,4,0,9,0,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148369⟩, True.intro⟩, step148370⟩, True.intro⟩, step148371⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148373 : Forces 13 101 11 [1,0,4,0,0,9,8,6,7,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148374 : Forces 13 101 11 [1,10,4,0,0,9,8,6,7,0,3,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step148375 : Forces 13 101 11 [1,0,4,10,0,9,8,6,7,0,3,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step226082 : Forces 13 101 12 [1,0,4,0,10,9,8,6,7,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step450819 : Forces 13 101 19 [1,11,4,0,10,9,8,6,7,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450820 : Forces 13 101 19 [1,11,4,18,10,9,8,6,7,0,3,2] [] Required := by
  refine collision 1 4 4 8 33 ?_
  decide +kernel

theorem step450821 : Forces 13 101 19 [1,11,4,0,10,9,8,6,7,18,3,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step450322 : Forces 13 101 18 [1,11,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step450819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448403 : Forces 13 101 17 [1,11,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine advance 5 7 ?_ step450322
  decide +kernel

theorem step441579 : Forces 13 101 16 [1,11,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine advance 0 3 ?_ step448403
  decide +kernel

theorem step424645 : Forces 13 101 15 [1,11,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine advance 1 3 ?_ step441579
  decide +kernel

theorem step387770 : Forces 13 101 14 [1,11,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine advance 6 8 ?_ step424645
  decide +kernel

theorem step318956 : Forces 13 101 13 [1,11,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387770
  decide +kernel

theorem step226083 : Forces 13 101 12 [1,11,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step318956
  decide +kernel

theorem step226084 : Forces 13 101 12 [1,0,4,11,10,9,8,6,7,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step226085 : Forces 13 101 12 [1,0,4,0,10,9,8,6,7,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step148376 : Forces 13 101 11 [1,0,4,0,10,9,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step226082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226083⟩, True.intro⟩, step226084⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148377 : Forces 13 101 11 [1,0,4,0,0,9,8,6,7,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86827 : Forces 13 101 10 [1,0,4,0,0,9,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step148373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148374⟩, True.intro⟩, step148375⟩, step148376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86828 : Forces 13 101 10 [1,0,4,0,0,0,8,6,7,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step41992 : Forces 13 101 9 [1,0,4,0,0,0,8,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step86823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86824⟩, True.intro⟩, step86825⟩, step86826⟩, step86827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41993 : Forces 13 101 9 [1,0,4,0,0,0,0,6,7,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19055 : Forces 13 101 8 [1,0,4,0,0,0,0,6,7,0,3,2] [] Required := by
  refine splitGap ?_ step41987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41988⟩, True.intro⟩, step41989⟩, step41990⟩, step41991⟩, step41992⟩, True.intro⟩, True.intro⟩, step41993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41994 : Forces 13 101 9 [1,0,4,0,0,0,0,6,0,7,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f1483162882),(1,p 0x324a504d13cd1083122082),(1,p 0x99294113cd14840e1882)] ?_
  decide +kernel

theorem step41995 : Forces 13 101 9 [1,8,4,0,0,0,0,6,0,7,3,2] [] Required := by
  refine collision 1 3 9 12 12 ?_
  decide +kernel

theorem step41996 : Forces 13 101 9 [1,0,4,8,0,0,0,6,0,7,3,2] [] Required := by
  refine collision 2 4 9 12 12 ?_
  decide +kernel

theorem step86829 : Forces 13 101 10 [1,0,4,0,8,0,0,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step86830 : Forces 13 101 10 [1,9,4,0,8,0,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86831 : Forces 13 101 10 [1,0,4,9,8,0,0,6,0,7,3,2] [] Required := by
  refine priced 20 [(2,p 0xc989413448314318818c3162882),(1,p 0x264a5044f18c50e1882),(1,p 0x318c)] ?_
  decide +kernel

theorem step226086 : Forces 13 101 12 [1,0,4,0,8,9,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step226087 : Forces 13 101 12 [1,11,4,0,8,9,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step226088 : Forces 13 101 12 [1,0,4,11,8,9,0,6,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step226089 : Forces 13 101 12 [1,0,4,0,8,9,11,6,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step226090 : Forces 13 101 12 [1,0,4,0,8,9,0,6,11,7,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148378 : Forces 13 101 11 [1,0,4,0,8,9,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step226086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226087⟩, True.intro⟩, step226088⟩, True.intro⟩, True.intro⟩, step226089⟩, True.intro⟩, step226090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86832 : Forces 13 101 10 [1,0,4,0,8,9,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148378
  decide +kernel

theorem step226091 : Forces 13 101 12 [1,0,4,0,8,0,9,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step226092 : Forces 13 101 12 [1,11,4,0,8,0,9,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step226093 : Forces 13 101 12 [1,0,4,11,8,0,9,6,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step387771 : Forces 13 101 14 [1,0,4,0,8,11,9,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387772 : Forces 13 101 14 [1,13,4,0,8,11,9,6,0,7,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step424646 : Forces 13 101 15 [1,0,4,13,8,11,9,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424647 : Forces 13 101 15 [1,14,4,13,8,11,9,6,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 15 ?_
  decide +kernel

theorem step424648 : Forces 13 101 15 [1,0,4,13,8,11,9,6,14,7,3,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step387773 : Forces 13 101 14 [1,0,4,13,8,11,9,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step424646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387774 : Forces 13 101 14 [1,0,4,0,8,11,9,6,13,7,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step318957 : Forces 13 101 13 [1,0,4,0,8,11,9,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step387771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387772⟩, True.intro⟩, step387773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226094 : Forces 13 101 12 [1,0,4,0,8,11,9,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318957
  decide +kernel

theorem step226095 : Forces 13 101 12 [1,0,4,0,8,0,9,6,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step148379 : Forces 13 101 11 [1,0,4,0,8,0,9,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step226091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226092⟩, True.intro⟩, step226093⟩, True.intro⟩, step226094⟩, True.intro⟩, True.intro⟩, step226095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86833 : Forces 13 101 10 [1,0,4,0,8,0,9,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148379
  decide +kernel

theorem step86834 : Forces 13 101 10 [1,0,4,0,8,0,0,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step41997 : Forces 13 101 9 [1,0,4,0,8,0,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step86829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86830⟩, True.intro⟩, step86831⟩, True.intro⟩, step86832⟩, step86833⟩, True.intro⟩, step86834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86835 : Forces 13 101 10 [1,0,4,0,0,8,0,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step86836 : Forces 13 101 10 [1,9,4,0,0,8,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step226096 : Forces 13 101 12 [1,0,4,9,0,8,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step226097 : Forces 13 101 12 [1,11,4,9,0,8,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step226098 : Forces 13 101 12 [1,0,4,9,11,8,0,6,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step424649 : Forces 13 101 15 [1,0,4,9,0,8,11,6,0,7,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step424650 : Forces 13 101 15 [1,14,4,9,0,8,11,6,0,7,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step441580 : Forces 13 101 16 [1,0,4,9,14,8,11,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step441581 : Forces 13 101 16 [1,15,4,9,14,8,11,6,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441582 : Forces 13 101 16 [1,0,4,9,14,8,11,6,15,7,3,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step424651 : Forces 13 101 15 [1,0,4,9,14,8,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step441580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step441581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424652 : Forces 13 101 15 [1,0,4,9,0,8,11,6,14,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step387775 : Forces 13 101 14 [1,0,4,9,0,8,11,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step424649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424650⟩, True.intro⟩, True.intro⟩, step424651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318958 : Forces 13 101 13 [1,0,4,9,0,8,11,6,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step387775
  decide +kernel

theorem step226099 : Forces 13 101 12 [1,0,4,9,0,8,11,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318958
  decide +kernel

theorem step226100 : Forces 13 101 12 [1,0,4,9,0,8,0,6,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e622394814a3162882),(1,p 0x990730f18a4122082),(1,p 0x88e730d14a40e1882)] ?_
  decide +kernel

theorem step148380 : Forces 13 101 11 [1,0,4,9,0,8,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step226096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226097⟩, True.intro⟩, True.intro⟩, step226098⟩, True.intro⟩, step226099⟩, True.intro⟩, step226100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86837 : Forces 13 101 10 [1,0,4,9,0,8,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148380
  decide +kernel

theorem step226101 : Forces 13 101 12 [1,0,4,0,9,8,0,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step226102 : Forces 13 101 12 [1,11,4,0,9,8,0,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step226103 : Forces 13 101 12 [1,0,4,11,9,8,0,6,0,7,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x1294911ce60e1882),(357,p 0x39ce)] ?_
  decide +kernel

theorem step226104 : Forces 13 101 12 [1,0,4,0,9,8,11,6,0,7,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step226105 : Forces 13 101 12 [1,0,4,0,9,8,0,6,11,7,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step148381 : Forces 13 101 11 [1,0,4,0,9,8,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step226101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226102⟩, True.intro⟩, step226103⟩, True.intro⟩, True.intro⟩, step226104⟩, True.intro⟩, step226105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86838 : Forces 13 101 10 [1,0,4,0,9,8,0,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148381
  decide +kernel

theorem step226106 : Forces 13 101 12 [1,0,4,0,0,8,9,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step226107 : Forces 13 101 12 [1,11,4,0,0,8,9,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step226108 : Forces 13 101 12 [1,0,4,11,0,8,9,6,0,7,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step387776 : Forces 13 101 14 [1,0,4,0,11,8,9,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387777 : Forces 13 101 14 [1,13,4,0,11,8,9,6,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step387778 : Forces 13 101 14 [1,0,4,13,11,8,9,6,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387779 : Forces 13 101 14 [1,0,4,0,11,8,9,6,13,7,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step318959 : Forces 13 101 13 [1,0,4,0,11,8,9,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step387776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387777⟩, True.intro⟩, step387778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226109 : Forces 13 101 12 [1,0,4,0,11,8,9,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318959
  decide +kernel

theorem step226110 : Forces 13 101 12 [1,0,4,0,0,8,9,6,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step148382 : Forces 13 101 11 [1,0,4,0,0,8,9,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step226106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226107⟩, True.intro⟩, step226108⟩, step226109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86839 : Forces 13 101 10 [1,0,4,0,0,8,9,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148382
  decide +kernel

theorem step86840 : Forces 13 101 10 [1,0,4,0,0,8,0,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step41998 : Forces 13 101 9 [1,0,4,0,0,8,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step86835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86836⟩, True.intro⟩, step86837⟩, step86838⟩, True.intro⟩, step86839⟩, True.intro⟩, step86840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86841 : Forces 13 101 10 [1,0,4,0,0,0,8,6,0,7,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step86842 : Forces 13 101 10 [1,9,4,0,0,0,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step86843 : Forces 13 101 10 [1,0,4,9,0,0,8,6,0,7,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98940949c89e314814a3122082),(1667,p 0xd14a50a1082),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step226111 : Forces 13 101 12 [1,0,4,0,9,0,8,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step226112 : Forces 13 101 12 [1,11,4,0,9,0,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step226113 : Forces 13 101 12 [1,0,4,11,9,0,8,6,0,7,3,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0624e4c831441881cc3162882),(653,p 0x64c4a05a4e448314398818c3162882),(1521,p 0x18c60a1082)] ?_
  decide +kernel

theorem step387780 : Forces 13 101 14 [1,0,4,0,9,11,8,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387781 : Forces 13 101 14 [1,13,4,0,9,11,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step441583 : Forces 13 101 16 [1,0,4,13,9,11,8,6,0,7,3,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step441584 : Forces 13 101 16 [1,15,4,13,9,11,8,6,0,7,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441585 : Forces 13 101 16 [1,0,4,13,9,11,8,6,15,7,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step424653 : Forces 13 101 15 [1,0,4,13,9,11,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step441583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step441584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387782 : Forces 13 101 14 [1,0,4,13,9,11,8,6,0,7,3,2] [] Required := by
  refine advance 6 8 ?_ step424653
  decide +kernel

theorem step387783 : Forces 13 101 14 [1,0,4,0,9,11,8,6,13,7,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step318960 : Forces 13 101 13 [1,0,4,0,9,11,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step387780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387781⟩, True.intro⟩, step387782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226114 : Forces 13 101 12 [1,0,4,0,9,11,8,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318960
  decide +kernel

theorem step226115 : Forces 13 101 12 [1,0,4,0,9,0,8,6,11,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step148383 : Forces 13 101 11 [1,0,4,0,9,0,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step226111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226112⟩, True.intro⟩, step226113⟩, True.intro⟩, step226114⟩, True.intro⟩, True.intro⟩, step226115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86844 : Forces 13 101 10 [1,0,4,0,9,0,8,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148383
  decide +kernel

theorem step226116 : Forces 13 101 12 [1,0,4,0,0,9,8,6,0,7,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f1483162882),(1,p 0x6494a04a4e3cd1083122082),(1,p 0x992940d14840e1882)] ?_
  decide +kernel

theorem step226117 : Forces 13 101 12 [1,11,4,0,0,9,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step387784 : Forces 13 101 14 [1,0,4,11,0,9,8,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step387785 : Forces 13 101 14 [1,13,4,11,0,9,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step448404 : Forces 13 101 17 [1,0,4,11,13,9,8,6,0,7,3,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step448405 : Forces 13 101 17 [1,16,4,11,13,9,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 5 7 17 ?_
  decide +kernel

theorem step448406 : Forces 13 101 17 [1,0,4,11,13,9,8,6,16,7,3,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step441586 : Forces 13 101 16 [1,0,4,11,13,9,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step448404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step448405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448406⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424654 : Forces 13 101 15 [1,0,4,11,13,9,8,6,0,7,3,2] [] Required := by
  refine advance 2 4 ?_ step441586
  decide +kernel

theorem step387786 : Forces 13 101 14 [1,0,4,11,13,9,8,6,0,7,3,2] [] Required := by
  refine advance 6 8 ?_ step424654
  decide +kernel

theorem step387787 : Forces 13 101 14 [1,0,4,11,0,9,8,6,13,7,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step318961 : Forces 13 101 13 [1,0,4,11,0,9,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step387784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387785⟩, True.intro⟩, True.intro⟩, step387786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226118 : Forces 13 101 12 [1,0,4,11,0,9,8,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318961
  decide +kernel

theorem step387788 : Forces 13 101 14 [1,0,4,0,11,9,8,6,0,7,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387789 : Forces 13 101 14 [1,13,4,0,11,9,8,6,0,7,3,2] [] Required := by
  refine collision 0 2 6 8 14 ?_
  decide +kernel

theorem step387790 : Forces 13 101 14 [1,0,4,13,11,9,8,6,0,7,3,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step387791 : Forces 13 101 14 [1,0,4,0,11,9,8,6,13,7,3,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step318962 : Forces 13 101 13 [1,0,4,0,11,9,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step387788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387789⟩, True.intro⟩, step387790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226119 : Forces 13 101 12 [1,0,4,0,11,9,8,6,0,7,3,2] [] Required := by
  refine advance 9 12 ?_ step318962
  decide +kernel

theorem step226120 : Forces 13 101 12 [1,0,4,0,0,9,8,6,11,7,3,2] [] Required := by
  refine collision 5 8 8 12 23 ?_
  decide +kernel

theorem step148384 : Forces 13 101 11 [1,0,4,0,0,9,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step226116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226117⟩, True.intro⟩, step226118⟩, step226119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86845 : Forces 13 101 10 [1,0,4,0,0,9,8,6,0,7,3,2] [] Required := by
  refine advance 9 11 ?_ step148384
  decide +kernel

theorem step86846 : Forces 13 101 10 [1,0,4,0,0,0,8,6,9,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x1344f1483162882),(1,p 0x113cd1083122082),(1,p 0x3cd14840e1882)] ?_
  decide +kernel

theorem step41999 : Forces 13 101 9 [1,0,4,0,0,0,8,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step86841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86842⟩, True.intro⟩, step86843⟩, step86844⟩, step86845⟩, True.intro⟩, True.intro⟩, step86846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42000 : Forces 13 101 9 [1,0,4,0,0,0,0,6,8,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f1483162882),(1,p 0x4d13cd1083122082),(1,p 0x113cd14840e1882)] ?_
  decide +kernel

theorem step19056 : Forces 13 101 8 [1,0,4,0,0,0,0,6,0,7,3,2] [] Required := by
  refine splitGap ?_ step41994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41995⟩, True.intro⟩, step41996⟩, step41997⟩, step41998⟩, step41999⟩, True.intro⟩, step42000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19057 : Forces 13 101 8 [1,0,4,0,0,0,0,0,6,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step86847 : Forces 13 101 10 [1,7,4,0,0,0,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca69a278a41852082902),(1,p 0x64c5249a689e68841842082102),(1,p 0xc5289a279a2908)] ?_
  decide +kernel

theorem step86848 : Forces 13 101 10 [1,7,4,9,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x3262925534cf18a40a51852882942),(769,p 0xc98a4934cf3462902946),(1539,p 0x89e318c)] ?_
  decide +kernel

theorem step86849 : Forces 13 101 10 [1,7,4,0,9,0,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924d13c631458a41842082102),(5000,p 0x89e318c)] ?_
  decide +kernel

theorem step148385 : Forces 13 101 11 [1,7,4,0,0,9,0,0,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step148386 : Forces 13 101 11 [1,7,4,10,0,9,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x64c5249a639cc3452902946),(1666,p 0x4c739c294a),(1667,p 0x739c294a)] ?_
  decide +kernel

theorem step148387 : Forces 13 101 11 [1,7,4,0,10,9,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49344739858a41842082102),(5000,p 0x2239ce)] ?_
  decide +kernel

theorem step387792 : Forces 13 101 14 [1,7,4,0,0,9,10,0,6,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step387793 : Forces 13 101 14 [1,7,4,13,0,9,10,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49321071a2948),(5000,p 0x8420294a)] ?_
  decide +kernel

theorem step424655 : Forces 13 101 15 [1,7,4,0,13,9,10,0,6,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step424656 : Forces 13 101 15 [1,7,4,14,13,9,10,0,6,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step441587 : Forces 13 101 16 [1,7,4,0,13,9,10,14,6,0,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step441588 : Forces 13 101 16 [1,7,4,15,13,9,10,14,6,0,3,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step441589 : Forces 13 101 16 [1,7,4,0,13,9,10,14,6,15,3,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step424657 : Forces 13 101 15 [1,7,4,0,13,9,10,14,6,0,3,2] [] Required := by
  refine splitGap ?_ step441587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step441588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424658 : Forces 13 101 15 [1,7,4,0,13,9,10,0,6,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step387794 : Forces 13 101 14 [1,7,4,0,13,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step424655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424657⟩, True.intro⟩, step424658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387795 : Forces 13 101 14 [1,7,4,0,0,9,10,13,6,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step387796 : Forces 13 101 14 [1,7,4,0,0,9,10,0,6,13,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step318963 : Forces 13 101 13 [1,7,4,0,0,9,10,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step387792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387793⟩, step387794⟩, True.intro⟩, True.intro⟩, step387795⟩, True.intro⟩, step387796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226121 : Forces 13 101 12 [1,7,4,0,0,9,10,0,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step318963
  decide +kernel

theorem step148388 : Forces 13 101 11 [1,7,4,0,0,9,10,0,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step226121
  decide +kernel

theorem step148389 : Forces 13 101 11 [1,7,4,0,0,9,0,10,6,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step148390 : Forces 13 101 11 [1,7,4,0,0,9,0,0,6,10,3,2] [] Required := by
  refine priced 4 [(1,p 0x4a504473986922106),(1,p 0x739c6922106)] ?_
  decide +kernel

theorem step86850 : Forces 13 101 10 [1,7,4,0,0,9,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step148385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step148386⟩, step148387⟩, True.intro⟩, step148388⟩, step148389⟩, True.intro⟩, step148390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86851 : Forces 13 101 10 [1,7,4,0,0,0,9,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79a58841842082102),(1666,p 0x84206962108),(1667,p 0x21081a294a),(1667,p 0x1a294a)] ?_
  decide +kernel

theorem step86852 : Forces 13 101 10 [1,7,4,0,0,0,0,9,6,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step86853 : Forces 13 101 10 [1,7,4,0,0,0,0,0,6,9,3,2] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step42001 : Forces 13 101 9 [1,7,4,0,0,0,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step86847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86848⟩, step86849⟩, step86850⟩, step86851⟩, step86852⟩, True.intro⟩, step86853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19058 : Forces 13 101 8 [1,7,4,0,0,0,0,0,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42001
  decide +kernel

end Pure13L101
