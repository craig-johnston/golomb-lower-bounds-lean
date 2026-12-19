import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42030 : Forces 13 101 9 [1,0,4,0,0,0,0,7,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step42031 : Forces 13 101 9 [1,8,4,0,0,0,0,7,6,0,3,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step86929 : Forces 13 101 10 [1,0,4,8,0,0,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a2394814a3162882),(1,p 0xc98a49344f18a4122082),(1,p 0x18a5113cd14a40e1882)] ?_
  decide +kernel

theorem step86930 : Forces 13 101 10 [1,9,4,8,0,0,0,7,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86931 : Forces 13 101 10 [1,0,4,8,9,0,0,7,6,0,3,2] [] Required := by
  refine priced 10002 [(789,p 0x19314918a4134c8314398818c3162882),(264,p 0x19314914a413447314318818c3162882),(263,p 0xc94a49318c6122082)] ?_
  decide +kernel

theorem step148510 : Forces 13 101 11 [1,0,4,8,0,9,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step148511 : Forces 13 101 11 [1,10,4,8,0,9,0,7,6,0,3,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f18a40a51852882942),(1,p 0x19314914a41320e61a2948),(6,p 0x739c294a)] ?_
  decide +kernel

theorem step148512 : Forces 13 101 11 [1,0,4,8,10,9,0,7,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step226228 : Forces 13 101 12 [1,0,4,8,0,9,10,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226229 : Forces 13 101 12 [1,11,4,8,0,9,10,7,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step226230 : Forces 13 101 12 [1,0,4,8,11,9,10,7,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 23 ?_
  decide +kernel

theorem step226231 : Forces 13 101 12 [1,0,4,8,0,9,10,7,6,11,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step148513 : Forces 13 101 11 [1,0,4,8,0,9,10,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226229⟩, True.intro⟩, True.intro⟩, step226230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148514 : Forces 13 101 11 [1,0,4,8,0,9,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86932 : Forces 13 101 10 [1,0,4,8,0,9,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148511⟩, True.intro⟩, True.intro⟩, step148512⟩, True.intro⟩, step148513⟩, True.intro⟩, True.intro⟩, step148514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148515 : Forces 13 101 11 [1,0,4,8,0,0,9,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step148516 : Forces 13 101 11 [1,10,4,8,0,0,9,7,6,0,3,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step148517 : Forces 13 101 11 [1,0,4,8,10,0,9,7,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step226232 : Forces 13 101 12 [1,0,4,8,0,10,9,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226233 : Forces 13 101 12 [1,11,4,8,0,10,9,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step226234 : Forces 13 101 12 [1,0,4,8,11,10,9,7,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step226235 : Forces 13 101 12 [1,0,4,8,0,10,9,7,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148518 : Forces 13 101 11 [1,0,4,8,0,10,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226233⟩, True.intro⟩, True.intro⟩, step226234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148519 : Forces 13 101 11 [1,0,4,8,0,0,9,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86933 : Forces 13 101 10 [1,0,4,8,0,0,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148516⟩, True.intro⟩, True.intro⟩, step148517⟩, step148518⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86934 : Forces 13 101 10 [1,0,4,8,0,0,0,7,6,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42032 : Forces 13 101 9 [1,0,4,8,0,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step86929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86930⟩, True.intro⟩, True.intro⟩, step86931⟩, step86932⟩, step86933⟩, True.intro⟩, True.intro⟩, step86934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86935 : Forces 13 101 10 [1,0,4,0,8,0,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step86936 : Forces 13 101 10 [1,9,4,0,8,0,0,7,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86937 : Forces 13 101 10 [1,0,4,9,8,0,0,7,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step148520 : Forces 13 101 11 [1,0,4,0,8,9,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step319039 : Forces 13 101 13 [1,10,4,0,8,9,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step319040 : Forces 13 101 13 [1,10,4,12,8,9,0,7,6,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x64c52462904c939841ca),(741,p 0x32629231482649cc),(2593,p 0x39ce)] ?_
  decide +kernel

theorem step448420 : Forces 13 101 17 [1,10,4,0,8,9,12,7,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448421 : Forces 13 101 17 [1,10,4,16,8,9,12,7,6,0,3,2] [] Required := by
  refine collision 2 5 5 8 28 ?_
  decide +kernel

theorem step448422 : Forces 13 101 17 [1,10,4,0,8,9,12,7,6,16,3,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step441627 : Forces 13 101 16 [1,10,4,0,8,9,12,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step448420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424724 : Forces 13 101 15 [1,10,4,0,8,9,12,7,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441627
  decide +kernel

theorem step387823 : Forces 13 101 14 [1,10,4,0,8,9,12,7,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424724
  decide +kernel

theorem step319041 : Forces 13 101 13 [1,10,4,0,8,9,12,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387823
  decide +kernel

theorem step319042 : Forces 13 101 13 [1,10,4,0,8,9,0,7,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226236 : Forces 13 101 12 [1,10,4,0,8,9,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step319039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319040⟩, True.intro⟩, True.intro⟩, step319041⟩, True.intro⟩, True.intro⟩, step319042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148521 : Forces 13 101 11 [1,10,4,0,8,9,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226236
  decide +kernel

theorem step148522 : Forces 13 101 11 [1,0,4,10,8,9,0,7,6,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c52462904c939841ca1ce4162882),(834,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step148523 : Forces 13 101 11 [1,0,4,0,8,9,10,7,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step148524 : Forces 13 101 11 [1,0,4,0,8,9,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86938 : Forces 13 101 10 [1,0,4,0,8,9,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148521⟩, True.intro⟩, step148522⟩, True.intro⟩, True.intro⟩, step148523⟩, True.intro⟩, True.intro⟩, step148524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148525 : Forces 13 101 11 [1,0,4,0,8,0,9,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step319043 : Forces 13 101 13 [1,10,4,0,8,0,9,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step319044 : Forces 13 101 13 [1,10,4,12,8,0,9,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step450324 : Forces 13 101 18 [1,10,4,0,8,12,9,7,6,0,3,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450325 : Forces 13 101 18 [1,10,4,17,8,12,9,7,6,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step450326 : Forces 13 101 18 [1,10,4,0,8,12,9,7,6,17,3,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step448423 : Forces 13 101 17 [1,10,4,0,8,12,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step450324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441628 : Forces 13 101 16 [1,10,4,0,8,12,9,7,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step448423
  decide +kernel

theorem step424725 : Forces 13 101 15 [1,10,4,0,8,12,9,7,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441628
  decide +kernel

theorem step387824 : Forces 13 101 14 [1,10,4,0,8,12,9,7,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424725
  decide +kernel

theorem step319045 : Forces 13 101 13 [1,10,4,0,8,12,9,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387824
  decide +kernel

theorem step319046 : Forces 13 101 13 [1,10,4,0,8,0,9,7,6,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step226237 : Forces 13 101 12 [1,10,4,0,8,0,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step319043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319044⟩, True.intro⟩, step319045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148526 : Forces 13 101 11 [1,10,4,0,8,0,9,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226237
  decide +kernel

theorem step148527 : Forces 13 101 11 [1,0,4,10,8,0,9,7,6,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step226238 : Forces 13 101 12 [1,0,4,0,8,10,9,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226239 : Forces 13 101 12 [1,11,4,0,8,10,9,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step226240 : Forces 13 101 12 [1,0,4,11,8,10,9,7,6,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step226241 : Forces 13 101 12 [1,0,4,0,8,10,9,7,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148528 : Forces 13 101 11 [1,0,4,0,8,10,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226239⟩, True.intro⟩, step226240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148529 : Forces 13 101 11 [1,0,4,0,8,0,9,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86939 : Forces 13 101 10 [1,0,4,0,8,0,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148526⟩, True.intro⟩, step148527⟩, True.intro⟩, step148528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86940 : Forces 13 101 10 [1,0,4,0,8,0,0,7,6,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step42033 : Forces 13 101 9 [1,0,4,0,8,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step86935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86936⟩, True.intro⟩, step86937⟩, True.intro⟩, step86938⟩, step86939⟩, True.intro⟩, True.intro⟩, step86940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86941 : Forces 13 101 10 [1,0,4,0,0,8,0,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step86942 : Forces 13 101 10 [1,9,4,0,0,8,0,7,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86943 : Forces 13 101 10 [1,0,4,9,0,8,0,7,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step148530 : Forces 13 101 11 [1,0,4,0,9,8,0,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step319047 : Forces 13 101 13 [1,10,4,0,9,8,0,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step319048 : Forces 13 101 13 [1,10,4,12,9,8,0,7,6,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x64c52462904c939841ca),(741,p 0x32629231482649cc),(2593,p 0x39ce)] ?_
  decide +kernel

theorem step448424 : Forces 13 101 17 [1,10,4,0,9,8,12,7,6,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448425 : Forces 13 101 17 [1,10,4,16,9,8,12,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step448426 : Forces 13 101 17 [1,10,4,0,9,8,12,7,6,16,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step441629 : Forces 13 101 16 [1,10,4,0,9,8,12,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step448424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424726 : Forces 13 101 15 [1,10,4,0,9,8,12,7,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441629
  decide +kernel

theorem step387825 : Forces 13 101 14 [1,10,4,0,9,8,12,7,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424726
  decide +kernel

theorem step319049 : Forces 13 101 13 [1,10,4,0,9,8,12,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387825
  decide +kernel

theorem step319050 : Forces 13 101 13 [1,10,4,0,9,8,0,7,6,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step226242 : Forces 13 101 12 [1,10,4,0,9,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step319047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319048⟩, True.intro⟩, True.intro⟩, step319049⟩, True.intro⟩, True.intro⟩, step319050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148531 : Forces 13 101 11 [1,10,4,0,9,8,0,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226242
  decide +kernel

theorem step148532 : Forces 13 101 11 [1,0,4,10,9,8,0,7,6,0,3,2] [] Required := by
  refine priced 9999 [(667,p 0x64c52462904c939841ca1ce4162882),(666,p 0x1931492641cc1ce5122082)] ?_
  decide +kernel

theorem step148533 : Forces 13 101 11 [1,0,4,0,9,8,10,7,6,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step148534 : Forces 13 101 11 [1,0,4,0,9,8,0,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86944 : Forces 13 101 10 [1,0,4,0,9,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148531⟩, True.intro⟩, step148532⟩, True.intro⟩, True.intro⟩, step148533⟩, True.intro⟩, True.intro⟩, step148534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148535 : Forces 13 101 11 [1,0,4,0,0,8,9,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step319051 : Forces 13 101 13 [1,10,4,0,0,8,9,7,6,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step319052 : Forces 13 101 13 [1,10,4,12,0,8,9,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step450824 : Forces 13 101 19 [1,10,4,0,12,8,9,7,6,0,3,2] [18] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step450825 : Forces 13 101 19 [1,10,4,18,12,8,9,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step450826 : Forces 13 101 19 [1,10,4,0,12,8,9,7,6,18,3,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step450327 : Forces 13 101 18 [1,10,4,0,12,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step450824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448427 : Forces 13 101 17 [1,10,4,0,12,8,9,7,6,0,3,2] [] Required := by
  refine advance 5 7 ?_ step450327
  decide +kernel

theorem step441630 : Forces 13 101 16 [1,10,4,0,12,8,9,7,6,0,3,2] [] Required := by
  refine advance 6 8 ?_ step448427
  decide +kernel

theorem step424727 : Forces 13 101 15 [1,10,4,0,12,8,9,7,6,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441630
  decide +kernel

theorem step387826 : Forces 13 101 14 [1,10,4,0,12,8,9,7,6,0,3,2] [] Required := by
  refine advance 1 3 ?_ step424727
  decide +kernel

theorem step319053 : Forces 13 101 13 [1,10,4,0,12,8,9,7,6,0,3,2] [] Required := by
  refine advance 7 9 ?_ step387826
  decide +kernel

theorem step319054 : Forces 13 101 13 [1,10,4,0,0,8,9,7,6,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step226243 : Forces 13 101 12 [1,10,4,0,0,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step319051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step319052⟩, step319053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step319054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148536 : Forces 13 101 11 [1,10,4,0,0,8,9,7,6,0,3,2] [] Required := by
  refine advance 0 2 ?_ step226243
  decide +kernel

theorem step226244 : Forces 13 101 12 [1,0,4,10,0,8,9,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226245 : Forces 13 101 12 [1,11,4,10,0,8,9,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step226246 : Forces 13 101 12 [1,0,4,10,11,8,9,7,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step226247 : Forces 13 101 12 [1,0,4,10,0,8,9,7,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148537 : Forces 13 101 11 [1,0,4,10,0,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226245⟩, True.intro⟩, True.intro⟩, step226246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226248 : Forces 13 101 12 [1,0,4,0,10,8,9,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226249 : Forces 13 101 12 [1,11,4,0,10,8,9,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step226250 : Forces 13 101 12 [1,0,4,11,10,8,9,7,6,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x3262923148162882),(1,p 0x193149122082),(1,p 0x314a0e1882)] ?_
  decide +kernel

theorem step226251 : Forces 13 101 12 [1,0,4,0,10,8,9,7,6,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step148538 : Forces 13 101 11 [1,0,4,0,10,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226249⟩, True.intro⟩, step226250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148539 : Forces 13 101 11 [1,0,4,0,0,8,9,7,6,10,3,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step86945 : Forces 13 101 10 [1,0,4,0,0,8,9,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148536⟩, True.intro⟩, step148537⟩, step148538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86946 : Forces 13 101 10 [1,0,4,0,0,8,0,7,6,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step42034 : Forces 13 101 9 [1,0,4,0,0,8,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step86941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86942⟩, True.intro⟩, step86943⟩, step86944⟩, True.intro⟩, step86945⟩, True.intro⟩, True.intro⟩, step86946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86947 : Forces 13 101 10 [1,0,4,0,0,0,8,7,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step86948 : Forces 13 101 10 [1,9,4,0,0,0,8,7,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step86949 : Forces 13 101 10 [1,0,4,9,0,0,8,7,6,0,3,2] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step148540 : Forces 13 101 11 [1,0,4,0,9,0,8,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step148541 : Forces 13 101 11 [1,10,4,0,9,0,8,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step148542 : Forces 13 101 11 [1,0,4,10,9,0,8,7,6,0,3,2] [] Required := by
  refine priced 10000 [(882,p 0xc98a48c520528e4c8314398818c3162882),(294,p 0xc94a48f18c5122082),(295,p 0x18c60e1882)] ?_
  decide +kernel

theorem step226252 : Forces 13 101 12 [1,0,4,0,9,10,8,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226253 : Forces 13 101 12 [1,11,4,0,9,10,8,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226254 : Forces 13 101 12 [1,0,4,11,9,10,8,7,6,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step226255 : Forces 13 101 12 [1,0,4,0,9,10,8,7,6,11,3,2] [] Required := by
  refine collision 4 7 7 11 27 ?_
  decide +kernel

theorem step148543 : Forces 13 101 11 [1,0,4,0,9,10,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226253⟩, True.intro⟩, step226254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148544 : Forces 13 101 11 [1,0,4,0,9,0,8,7,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86950 : Forces 13 101 10 [1,0,4,0,9,0,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148541⟩, True.intro⟩, step148542⟩, True.intro⟩, step148543⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148545 : Forces 13 101 11 [1,0,4,0,0,9,8,7,6,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step148546 : Forces 13 101 11 [1,10,4,0,0,9,8,7,6,0,3,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step226256 : Forces 13 101 12 [1,0,4,10,0,9,8,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step226257 : Forces 13 101 12 [1,11,4,10,0,9,8,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226258 : Forces 13 101 12 [1,0,4,10,11,9,8,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step226259 : Forces 13 101 12 [1,0,4,10,0,9,8,7,6,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step148547 : Forces 13 101 11 [1,0,4,10,0,9,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226257⟩, True.intro⟩, True.intro⟩, step226258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step226260 : Forces 13 101 12 [1,0,4,0,10,9,8,7,6,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step226261 : Forces 13 101 12 [1,11,4,0,10,9,8,7,6,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step226262 : Forces 13 101 12 [1,0,4,11,10,9,8,7,6,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step226263 : Forces 13 101 12 [1,0,4,0,10,9,8,7,6,11,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step148548 : Forces 13 101 11 [1,0,4,0,10,9,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step226260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step226261⟩, True.intro⟩, step226262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step226263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148549 : Forces 13 101 11 [1,0,4,0,0,9,8,7,6,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step86951 : Forces 13 101 10 [1,0,4,0,0,9,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step148545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148546⟩, True.intro⟩, step148547⟩, step148548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step148549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86952 : Forces 13 101 10 [1,0,4,0,0,0,8,7,6,9,3,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step42035 : Forces 13 101 9 [1,0,4,0,0,0,8,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step86947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step86948⟩, True.intro⟩, step86949⟩, step86950⟩, step86951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42036 : Forces 13 101 9 [1,0,4,0,0,0,0,7,6,8,3,2] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step19063 : Forces 13 101 8 [1,0,4,0,0,0,0,7,6,0,3,2] [] Required := by
  refine splitGap ?_ step42030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42031⟩, True.intro⟩, step42032⟩, step42033⟩, step42034⟩, step42035⟩, True.intro⟩, True.intro⟩, step42036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19064 : Forces 13 101 8 [1,0,4,0,0,0,0,0,6,7,3,2] [] Required := by
  refine priced 10000 [(48,p 0x195d54d120831a3082),(104,p 0x195d54cf1c831a3082),(48,p 0x195d544f1c831a3082),(19,p 0x195d144f1c83162882),(200,p 0x195d144d1883162882),(200,p 0x1955144d1883162882),(19,p 0x1755144d1883162882),(19,p 0x174513cd1483162882),(57,p 0x174513cb1483122082),(38,p 0x154513cb1483122082),(19,p 0x1545134b1483122082),(915,p 0x1144f34910830e1882)] ?_
  decide +kernel

theorem step19065 : Forces 13 101 8 [1,0,4,0,0,0,0,0,0,6,3,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d344f1483162882),(1,p 0x6534d13cd1083122082),(1,p 0x134d13cd14840e1882)] ?_
  decide +kernel

theorem step19066 : Forces 13 101 8 [1,7,4,0,0,0,0,0,0,6,3,2] [] Required := by
  refine collision 1 3 9 12 11 ?_
  decide +kernel

theorem step19067 : Forces 13 101 8 [1,0,4,7,0,0,0,0,0,6,3,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step42037 : Forces 13 101 9 [1,0,4,0,7,0,0,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f1483162882),(1,p 0x329a688e628d1083122082),(1,p 0x9a689e318a14840e1882)] ?_
  decide +kernel

theorem step42038 : Forces 13 101 9 [1,8,4,0,7,0,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42039 : Forces 13 101 9 [1,0,4,8,7,0,0,0,0,6,3,2] [] Required := by
  refine priced 10000 [(48,p 0x19657549314418820c31a3082),(104,p 0x1965754931439881cc31a3082),(48,p 0x1965754831439881cc31a3082),(19,p 0x1965744831439881cc3162882),(200,p 0x19657448314318818c3162882),(200,p 0x19655448314318818c3162882),(19,p 0x195d5448314318818c3162882),(19,p 0xcae8a2398a18c4162882),(57,p 0x6574511cc5122082),(38,p 0x6554511cc5122082),(19,p 0x55545118c5122082),(915,p 0x55144f18c50e1882)] ?_
  decide +kernel

theorem step148550 : Forces 13 101 11 [1,0,4,0,7,8,0,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f1483162882),(1,p 0x194d320e60e728d1083122082),(1,p 0x269a239cc14840e1882)] ?_
  decide +kernel

theorem step148551 : Forces 13 101 11 [1,10,4,0,7,8,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148552 : Forces 13 101 11 [1,0,4,10,7,8,0,0,0,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x6594c939841ca1ce4162882),(1,p 0x329a641cc1ce5122082),(1,p 0x134d11ce60e1882)] ?_
  decide +kernel

theorem step148553 : Forces 13 101 11 [1,0,4,0,7,8,10,0,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(417,p 0x32990838b14830e1882),(833,p 0x2e890838b14830e1882),(417,p 0x2e890838910830e1882),(2917,p 0x4210)] ?_
  decide +kernel

theorem step319055 : Forces 13 101 13 [1,0,4,0,7,8,0,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step319056 : Forces 13 101 13 [1,12,4,0,7,8,0,10,0,6,3,2] [] Required := by
  refine priced 9998 [(833,p 0x64c4a0990730839468c41852082902),(1667,p 0x12948739c2108),(833,p 0x94a439ce),(1667,p 0x39ce)] ?_
  decide +kernel

theorem step319057 : Forces 13 101 13 [1,0,4,12,7,8,0,10,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x1931282241cc20e5122082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step387827 : Forces 13 101 14 [1,0,4,0,7,8,12,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387828 : Forces 13 101 14 [1,13,4,0,7,8,12,10,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0x2929122106)] ?_
  decide +kernel

theorem step387829 : Forces 13 101 14 [1,0,4,13,7,8,12,10,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step387830 : Forces 13 101 14 [1,0,4,0,7,8,12,10,13,6,3,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step319058 : Forces 13 101 13 [1,0,4,0,7,8,12,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387828⟩, True.intro⟩, step387829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319059 : Forces 13 101 13 [1,0,4,0,7,8,0,10,12,6,3,2] [] Required := by
  refine priced 5 [(1,p 0x1120e60e728d14830e1882)] ?_
  decide +kernel

theorem step226264 : Forces 13 101 12 [1,0,4,0,7,8,0,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step319055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319056⟩, True.intro⟩, step319057⟩, True.intro⟩, True.intro⟩, step319058⟩, True.intro⟩, step319059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148554 : Forces 13 101 11 [1,0,4,0,7,8,0,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226264
  decide +kernel

theorem step148555 : Forces 13 101 11 [1,0,4,0,7,8,0,0,10,6,3,2] [] Required := by
  refine priced 5000 [(156,p 0x65524e612728f18830e1882),(521,p 0x4d11ce60e728d14830e1882),(52,p 0x4cf1ce60e728d14830e1882),(521,p 0x99e39cc14840e1882)] ?_
  decide +kernel

theorem step86953 : Forces 13 101 10 [1,0,4,0,7,8,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step148550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148551⟩, True.intro⟩, step148552⟩, True.intro⟩, True.intro⟩, step148553⟩, step148554⟩, step148555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42040 : Forces 13 101 9 [1,0,4,0,7,8,0,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86953
  decide +kernel

theorem step148556 : Forces 13 101 11 [1,0,4,0,7,0,8,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step148557 : Forces 13 101 11 [1,10,4,0,7,0,8,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148558 : Forces 13 101 11 [1,0,4,10,7,0,8,0,0,6,3,2] [] Required := by
  refine priced 10002 [(816,p 0xcb24a0e44831439881cc3162882),(511,p 0x32990838f18c5122082),(102,p 0x26890838f18c50e1882),(918,p 0x4210)] ?_
  decide +kernel

theorem step148559 : Forces 13 101 11 [1,0,4,0,7,10,8,0,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x653210710830d14830e1882),(417,p 0x32990838b14830e1882),(833,p 0x2e890838b14830e1882),(417,p 0x2e890838910830e1882),(2917,p 0x4210)] ?_
  decide +kernel

theorem step319060 : Forces 13 101 13 [1,0,4,0,7,0,8,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step319061 : Forces 13 101 13 [1,12,4,0,7,0,8,10,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step319062 : Forces 13 101 13 [1,0,4,12,7,0,8,10,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314398818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step387831 : Forces 13 101 14 [1,0,4,0,7,12,8,10,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387832 : Forces 13 101 14 [1,13,4,0,7,12,8,10,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step387833 : Forces 13 101 14 [1,0,4,13,7,12,8,10,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step387834 : Forces 13 101 14 [1,0,4,0,7,12,8,10,13,6,3,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step319063 : Forces 13 101 13 [1,0,4,0,7,12,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step387831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387832⟩, True.intro⟩, step387833⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319064 : Forces 13 101 13 [1,0,4,0,7,0,8,10,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step226265 : Forces 13 101 12 [1,0,4,0,7,0,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step319060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319061⟩, True.intro⟩, step319062⟩, True.intro⟩, step319063⟩, True.intro⟩, True.intro⟩, step319064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148560 : Forces 13 101 11 [1,0,4,0,7,0,8,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226265
  decide +kernel

theorem step148561 : Forces 13 101 11 [1,0,4,0,7,0,8,0,10,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step86954 : Forces 13 101 10 [1,0,4,0,7,0,8,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step148556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148557⟩, True.intro⟩, step148558⟩, True.intro⟩, step148559⟩, True.intro⟩, step148560⟩, step148561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42041 : Forces 13 101 9 [1,0,4,0,7,0,8,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86954
  decide +kernel

theorem step148562 : Forces 13 101 11 [1,0,4,0,7,0,0,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step148563 : Forces 13 101 11 [1,10,4,0,7,0,0,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step148564 : Forces 13 101 11 [1,0,4,10,7,0,0,8,0,6,3,2] [] Required := by
  refine priced 9998 [(769,p 0xc989415448314398818c3162882),(769,p 0x2a4a5044f18c50e1882),(385,p 0x44d18c50a1082)] ?_
  decide +kernel

theorem step319065 : Forces 13 101 13 [1,0,4,0,7,10,0,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step319066 : Forces 13 101 13 [1,12,4,0,7,10,0,8,0,6,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step319067 : Forces 13 101 13 [1,0,4,12,7,10,0,8,0,6,3,2] [] Required := by
  refine priced 10000 [(1071,p 0x1931282641cc20e5162882),(358,p 0x1294911ce60e1882)] ?_
  decide +kernel

theorem step387835 : Forces 13 101 14 [1,0,4,0,7,10,12,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387836 : Forces 13 101 14 [1,13,4,0,7,10,12,8,0,6,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step387837 : Forces 13 101 14 [1,0,4,13,7,10,12,8,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step387838 : Forces 13 101 14 [1,0,4,0,7,10,12,8,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step319068 : Forces 13 101 13 [1,0,4,0,7,10,12,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387836⟩, True.intro⟩, step387837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319069 : Forces 13 101 13 [1,0,4,0,7,10,0,8,12,6,3,2] [] Required := by
  refine priced 10002 [(556,p 0x1324e610728d1883162882),(555,p 0x1320e60e728b1483122082),(556,p 0x111ce60e728910830e1882)] ?_
  decide +kernel

theorem step226266 : Forces 13 101 12 [1,0,4,0,7,10,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step319065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319066⟩, True.intro⟩, step319067⟩, True.intro⟩, True.intro⟩, step319068⟩, True.intro⟩, step319069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148565 : Forces 13 101 11 [1,0,4,0,7,10,0,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226266
  decide +kernel

theorem step319070 : Forces 13 101 13 [1,0,4,0,7,0,10,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step319071 : Forces 13 101 13 [1,12,4,0,7,0,10,8,0,6,3,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step319072 : Forces 13 101 13 [1,0,4,12,7,0,10,8,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0x64c4a0524e448314398818c3162882),(834,p 0x14948f18c50e1882)] ?_
  decide +kernel

theorem step387839 : Forces 13 101 14 [1,0,4,0,7,12,10,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step387840 : Forces 13 101 14 [1,13,4,0,7,12,10,8,0,6,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step424728 : Forces 13 101 15 [1,0,4,13,7,12,10,8,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step424729 : Forces 13 101 15 [1,14,4,13,7,12,10,8,0,6,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step424730 : Forces 13 101 15 [1,0,4,13,7,12,10,8,14,6,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step387841 : Forces 13 101 14 [1,0,4,13,7,12,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step424728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step424729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387842 : Forces 13 101 14 [1,0,4,0,7,12,10,8,13,6,3,2] [] Required := by
  refine collision 5 7 8 11 22 ?_
  decide +kernel

theorem step319073 : Forces 13 101 13 [1,0,4,0,7,12,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step387839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step387840⟩, True.intro⟩, step387841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step319074 : Forces 13 101 13 [1,0,4,0,7,0,10,8,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step226267 : Forces 13 101 12 [1,0,4,0,7,0,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step319070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step319071⟩, True.intro⟩, step319072⟩, True.intro⟩, step319073⟩, True.intro⟩, True.intro⟩, step319074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step148566 : Forces 13 101 11 [1,0,4,0,7,0,10,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step226267
  decide +kernel

theorem step148567 : Forces 13 101 11 [1,0,4,0,7,0,0,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step86955 : Forces 13 101 10 [1,0,4,0,7,0,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step148562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step148563⟩, True.intro⟩, step148564⟩, True.intro⟩, step148565⟩, step148566⟩, True.intro⟩, step148567⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42042 : Forces 13 101 9 [1,0,4,0,7,0,0,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step86955
  decide +kernel

theorem step42043 : Forces 13 101 9 [1,0,4,0,7,0,0,0,8,6,3,2] [] Required := by
  refine priced 10002 [(179,p 0xcaa78e628d1883162882),(357,p 0xaa678e628d18830e1882),(893,p 0xaa678e628b14830e1882),(357,p 0x9a278e628b14830e1882),(178,p 0x2689e318a14840e1882),(357,p 0x2679e318a14840e1882)] ?_
  decide +kernel

theorem step19068 : Forces 13 101 8 [1,0,4,0,7,0,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42038⟩, True.intro⟩, step42039⟩, True.intro⟩, step42040⟩, step42041⟩, step42042⟩, step42043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
