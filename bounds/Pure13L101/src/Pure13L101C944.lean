import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33216 : Forces 13 101 9 [1,3,0,0,0,6,0,0,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step129433 : Forces 13 101 11 [1,3,8,0,0,6,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step129434 : Forces 13 101 11 [1,3,8,10,0,6,0,0,5,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step129435 : Forces 13 101 11 [1,3,8,0,10,6,0,0,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step129436 : Forces 13 101 11 [1,3,8,0,0,6,10,0,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step129437 : Forces 13 101 11 [1,3,8,0,0,6,0,10,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step129438 : Forces 13 101 11 [1,3,8,0,0,6,0,0,5,10,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x5511ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step71341 : Forces 13 101 10 [1,3,8,0,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129434⟩, step129435⟩, True.intro⟩, step129436⟩, step129437⟩, True.intro⟩, step129438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33217 : Forces 13 101 9 [1,3,8,0,0,6,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71341
  decide +kernel

theorem step129439 : Forces 13 101 11 [1,3,0,8,0,6,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204237 : Forces 13 101 12 [1,3,10,8,0,6,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step204238 : Forces 13 101 12 [1,3,10,8,11,6,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step295062 : Forces 13 101 13 [1,3,10,8,0,6,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295063 : Forces 13 101 13 [1,3,10,8,12,6,11,0,5,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step295064 : Forces 13 101 13 [1,3,10,8,0,6,11,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295065 : Forces 13 101 13 [1,3,10,8,0,6,11,0,5,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step204239 : Forces 13 101 12 [1,3,10,8,0,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295063⟩, True.intro⟩, True.intro⟩, step295064⟩, True.intro⟩, step295065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295066 : Forces 13 101 13 [1,3,10,8,0,6,0,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step295067 : Forces 13 101 13 [1,3,10,8,12,6,0,11,5,0,7,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step295068 : Forces 13 101 13 [1,3,10,8,0,6,12,11,5,0,7,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step295069 : Forces 13 101 13 [1,3,10,8,0,6,0,11,5,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step204240 : Forces 13 101 12 [1,3,10,8,0,6,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295067⟩, True.intro⟩, step295068⟩, True.intro⟩, True.intro⟩, step295069⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204241 : Forces 13 101 12 [1,3,10,8,0,6,0,0,5,11,7,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step129440 : Forces 13 101 11 [1,3,10,8,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204238⟩, True.intro⟩, step204239⟩, step204240⟩, True.intro⟩, step204241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204242 : Forces 13 101 12 [1,3,0,8,10,6,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204243 : Forces 13 101 12 [1,3,11,8,10,6,0,0,5,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step295070 : Forces 13 101 13 [1,3,0,8,10,6,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295071 : Forces 13 101 13 [1,3,12,8,10,6,11,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step295072 : Forces 13 101 13 [1,3,0,8,10,6,11,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295073 : Forces 13 101 13 [1,3,0,8,10,6,11,0,5,12,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step204244 : Forces 13 101 12 [1,3,0,8,10,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295072⟩, True.intro⟩, step295073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204245 : Forces 13 101 12 [1,3,0,8,10,6,0,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204246 : Forces 13 101 12 [1,3,0,8,10,6,0,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step129441 : Forces 13 101 11 [1,3,0,8,10,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204244⟩, step204245⟩, True.intro⟩, step204246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204247 : Forces 13 101 12 [1,3,0,8,0,6,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step295074 : Forces 13 101 13 [1,3,11,8,0,6,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step295075 : Forces 13 101 13 [1,3,11,8,12,6,10,0,5,0,7,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step295076 : Forces 13 101 13 [1,3,11,8,0,6,10,12,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step295077 : Forces 13 101 13 [1,3,11,8,0,6,10,0,5,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step204248 : Forces 13 101 12 [1,3,11,8,0,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295075⟩, True.intro⟩, True.intro⟩, step295076⟩, True.intro⟩, step295077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295078 : Forces 13 101 13 [1,3,0,8,11,6,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295079 : Forces 13 101 13 [1,3,12,8,11,6,10,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295080 : Forces 13 101 13 [1,3,0,8,11,6,10,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295081 : Forces 13 101 13 [1,3,0,8,11,6,10,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step204249 : Forces 13 101 12 [1,3,0,8,11,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295080⟩, True.intro⟩, step295081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204250 : Forces 13 101 12 [1,3,0,8,0,6,10,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204251 : Forces 13 101 12 [1,3,0,8,0,6,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129442 : Forces 13 101 11 [1,3,0,8,0,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204248⟩, True.intro⟩, step204249⟩, True.intro⟩, True.intro⟩, step204250⟩, True.intro⟩, step204251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204252 : Forces 13 101 12 [1,3,0,8,0,6,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204253 : Forces 13 101 12 [1,3,11,8,0,6,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295082 : Forces 13 101 13 [1,3,0,8,11,6,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295083 : Forces 13 101 13 [1,3,12,8,11,6,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372847 : Forces 13 101 14 [1,3,0,8,11,6,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372848 : Forces 13 101 14 [1,3,13,8,11,6,12,10,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step372849 : Forces 13 101 14 [1,3,0,8,11,6,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step295084 : Forces 13 101 13 [1,3,0,8,11,6,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295085 : Forces 13 101 13 [1,3,0,8,11,6,0,10,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step204254 : Forces 13 101 12 [1,3,0,8,11,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295084⟩, True.intro⟩, True.intro⟩, step295085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295086 : Forces 13 101 13 [1,3,0,8,0,6,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295087 : Forces 13 101 13 [1,3,12,8,0,6,11,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295088 : Forces 13 101 13 [1,3,0,8,12,6,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step295089 : Forces 13 101 13 [1,3,0,8,0,6,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204255 : Forces 13 101 12 [1,3,0,8,0,6,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295087⟩, True.intro⟩, step295088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295090 : Forces 13 101 13 [1,3,0,8,0,6,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step295091 : Forces 13 101 13 [1,3,12,8,0,6,0,10,5,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step295092 : Forces 13 101 13 [1,3,0,8,12,6,0,10,5,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step295093 : Forces 13 101 13 [1,3,0,8,0,6,12,10,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204256 : Forces 13 101 12 [1,3,0,8,0,6,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step295090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295091⟩, True.intro⟩, step295092⟩, True.intro⟩, step295093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129443 : Forces 13 101 11 [1,3,0,8,0,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204253⟩, True.intro⟩, step204254⟩, True.intro⟩, step204255⟩, True.intro⟩, True.intro⟩, step204256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204257 : Forces 13 101 12 [1,3,0,8,0,6,0,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step204258 : Forces 13 101 12 [1,3,11,8,0,6,0,0,5,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step204259 : Forces 13 101 12 [1,3,0,8,11,6,0,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step204260 : Forces 13 101 12 [1,3,0,8,0,6,11,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step204261 : Forces 13 101 12 [1,3,0,8,0,6,0,11,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129444 : Forces 13 101 11 [1,3,0,8,0,6,0,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204258⟩, True.intro⟩, step204259⟩, True.intro⟩, step204260⟩, step204261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71342 : Forces 13 101 10 [1,3,0,8,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129440⟩, True.intro⟩, step129441⟩, True.intro⟩, step129442⟩, step129443⟩, True.intro⟩, step129444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33218 : Forces 13 101 9 [1,3,0,8,0,6,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71342
  decide +kernel

theorem step129445 : Forces 13 101 11 [1,3,0,0,8,6,0,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step129446 : Forces 13 101 11 [1,3,10,0,8,6,0,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step204262 : Forces 13 101 12 [1,3,0,10,8,6,0,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step204263 : Forces 13 101 12 [1,3,11,10,8,6,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step295094 : Forces 13 101 13 [1,3,0,10,8,6,11,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295095 : Forces 13 101 13 [1,3,12,10,8,6,11,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step295096 : Forces 13 101 13 [1,3,0,10,8,6,11,12,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295097 : Forces 13 101 13 [1,3,0,10,8,6,11,0,5,12,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step204264 : Forces 13 101 12 [1,3,0,10,8,6,11,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295096⟩, True.intro⟩, step295097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295098 : Forces 13 101 13 [1,3,0,10,8,6,0,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295099 : Forces 13 101 13 [1,3,12,10,8,6,0,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step295100 : Forces 13 101 13 [1,3,0,10,8,6,12,11,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step295101 : Forces 13 101 13 [1,3,0,10,8,6,0,11,5,12,7,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step204265 : Forces 13 101 12 [1,3,0,10,8,6,0,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295100⟩, True.intro⟩, True.intro⟩, step295101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204266 : Forces 13 101 12 [1,3,0,10,8,6,0,0,5,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step129447 : Forces 13 101 11 [1,3,0,10,8,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204264⟩, step204265⟩, True.intro⟩, step204266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204267 : Forces 13 101 12 [1,3,0,0,8,6,10,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step204268 : Forces 13 101 12 [1,3,11,0,8,6,10,0,5,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step295102 : Forces 13 101 13 [1,3,0,11,8,6,10,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295103 : Forces 13 101 13 [1,3,12,11,8,6,10,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step372850 : Forces 13 101 14 [1,3,0,11,8,6,10,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372851 : Forces 13 101 14 [1,3,13,11,8,6,10,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372852 : Forces 13 101 14 [1,3,0,11,8,6,10,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step295104 : Forces 13 101 13 [1,3,0,11,8,6,10,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295105 : Forces 13 101 13 [1,3,0,11,8,6,10,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step204269 : Forces 13 101 12 [1,3,0,11,8,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295104⟩, True.intro⟩, step295105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204270 : Forces 13 101 12 [1,3,0,0,8,6,10,11,5,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step204271 : Forces 13 101 12 [1,3,0,0,8,6,10,0,5,11,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step129448 : Forces 13 101 11 [1,3,0,0,8,6,10,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204268⟩, step204269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204270⟩, True.intro⟩, step204271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204272 : Forces 13 101 12 [1,3,0,0,8,6,0,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step204273 : Forces 13 101 12 [1,3,11,0,8,6,0,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295106 : Forces 13 101 13 [1,3,0,11,8,6,0,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295107 : Forces 13 101 13 [1,3,12,11,8,6,0,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372853 : Forces 13 101 14 [1,3,0,11,8,6,12,10,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372854 : Forces 13 101 14 [1,3,13,11,8,6,12,10,5,0,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step372855 : Forces 13 101 14 [1,3,0,11,8,6,12,10,5,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step295108 : Forces 13 101 13 [1,3,0,11,8,6,12,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step372853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295109 : Forces 13 101 13 [1,3,0,11,8,6,0,10,5,12,7,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step204274 : Forces 13 101 12 [1,3,0,11,8,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295108⟩, True.intro⟩, True.intro⟩, step295109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295110 : Forces 13 101 13 [1,3,0,0,8,6,11,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295111 : Forces 13 101 13 [1,3,12,0,8,6,11,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295112 : Forces 13 101 13 [1,3,0,12,8,6,11,10,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step295113 : Forces 13 101 13 [1,3,0,0,8,6,11,10,5,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step204275 : Forces 13 101 12 [1,3,0,0,8,6,11,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295111⟩, step295112⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295114 : Forces 13 101 13 [1,3,0,0,8,6,0,10,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step295115 : Forces 13 101 13 [1,3,12,0,8,6,0,10,5,11,7,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step295116 : Forces 13 101 13 [1,3,0,12,8,6,0,10,5,11,7,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step295117 : Forces 13 101 13 [1,3,0,0,8,6,12,10,5,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204276 : Forces 13 101 12 [1,3,0,0,8,6,0,10,5,11,7,2] [] Required := by
  refine splitGap ?_ step295114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295115⟩, step295116⟩, True.intro⟩, True.intro⟩, step295117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129449 : Forces 13 101 11 [1,3,0,0,8,6,0,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204273⟩, step204274⟩, True.intro⟩, True.intro⟩, step204275⟩, True.intro⟩, True.intro⟩, step204276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204277 : Forces 13 101 12 [1,3,0,0,8,6,0,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step204278 : Forces 13 101 12 [1,3,11,0,8,6,0,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step204279 : Forces 13 101 12 [1,3,0,11,8,6,0,0,5,10,7,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step204280 : Forces 13 101 12 [1,3,0,0,8,6,11,0,5,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step295118 : Forces 13 101 13 [1,3,0,0,8,6,0,11,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step295119 : Forces 13 101 13 [1,3,12,0,8,6,0,11,5,10,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step295120 : Forces 13 101 13 [1,3,0,12,8,6,0,11,5,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step295121 : Forces 13 101 13 [1,3,0,0,8,6,12,11,5,10,7,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step204281 : Forces 13 101 12 [1,3,0,0,8,6,0,11,5,10,7,2] [] Required := by
  refine splitGap ?_ step295118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295119⟩, step295120⟩, True.intro⟩, True.intro⟩, step295121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129450 : Forces 13 101 11 [1,3,0,0,8,6,0,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204278⟩, step204279⟩, True.intro⟩, True.intro⟩, step204280⟩, step204281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71343 : Forces 13 101 10 [1,3,0,0,8,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129446⟩, step129447⟩, True.intro⟩, True.intro⟩, step129448⟩, step129449⟩, True.intro⟩, step129450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33219 : Forces 13 101 9 [1,3,0,0,8,6,0,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71343
  decide +kernel

theorem step129451 : Forces 13 101 11 [1,3,0,0,0,6,8,0,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step129452 : Forces 13 101 11 [1,3,10,0,0,6,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step204282 : Forces 13 101 12 [1,3,0,10,0,6,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step204283 : Forces 13 101 12 [1,3,11,10,0,6,8,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step295122 : Forces 13 101 13 [1,3,0,10,11,6,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295123 : Forces 13 101 13 [1,3,12,10,11,6,8,0,5,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step295124 : Forces 13 101 13 [1,3,0,10,11,6,8,12,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295125 : Forces 13 101 13 [1,3,0,10,11,6,8,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204284 : Forces 13 101 12 [1,3,0,10,11,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295124⟩, True.intro⟩, step295125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295126 : Forces 13 101 13 [1,3,0,10,0,6,8,11,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295127 : Forces 13 101 13 [1,3,12,10,0,6,8,11,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step372856 : Forces 13 101 14 [1,3,0,10,12,6,8,11,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372857 : Forces 13 101 14 [1,3,13,10,12,6,8,11,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372858 : Forces 13 101 14 [1,3,0,10,12,6,8,11,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step295128 : Forces 13 101 13 [1,3,0,10,12,6,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step372856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295129 : Forces 13 101 13 [1,3,0,10,0,6,8,11,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204285 : Forces 13 101 12 [1,3,0,10,0,6,8,11,5,0,7,2] [] Required := by
  refine splitGap ?_ step295126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295127⟩, True.intro⟩, step295128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295130 : Forces 13 101 13 [1,3,0,10,0,6,8,0,5,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295131 : Forces 13 101 13 [1,3,12,10,0,6,8,0,5,11,7,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step295132 : Forces 13 101 13 [1,3,0,10,12,6,8,0,5,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step295133 : Forces 13 101 13 [1,3,0,10,0,6,8,12,5,11,7,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step204286 : Forces 13 101 12 [1,3,0,10,0,6,8,0,5,11,7,2] [] Required := by
  refine splitGap ?_ step295130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295131⟩, True.intro⟩, step295132⟩, True.intro⟩, True.intro⟩, step295133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129453 : Forces 13 101 11 [1,3,0,10,0,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204283⟩, True.intro⟩, step204284⟩, True.intro⟩, True.intro⟩, step204285⟩, True.intro⟩, step204286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204287 : Forces 13 101 12 [1,3,0,0,10,6,8,0,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step204288 : Forces 13 101 12 [1,3,11,0,10,6,8,0,5,0,7,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step295134 : Forces 13 101 13 [1,3,0,11,10,6,8,0,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step295135 : Forces 13 101 13 [1,3,12,11,10,6,8,0,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step372859 : Forces 13 101 14 [1,3,0,11,10,6,8,12,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372860 : Forces 13 101 14 [1,3,13,11,10,6,8,12,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372861 : Forces 13 101 14 [1,3,0,11,10,6,8,12,5,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step295136 : Forces 13 101 13 [1,3,0,11,10,6,8,12,5,0,7,2] [] Required := by
  refine splitGap ?_ step372859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295137 : Forces 13 101 13 [1,3,0,11,10,6,8,0,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204289 : Forces 13 101 12 [1,3,0,11,10,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step295134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295136⟩, True.intro⟩, step295137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204290 : Forces 13 101 12 [1,3,0,0,10,6,8,11,5,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step204291 : Forces 13 101 12 [1,3,0,0,10,6,8,0,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129454 : Forces 13 101 11 [1,3,0,0,10,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step204287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204288⟩, step204289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204290⟩, True.intro⟩, step204291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204292 : Forces 13 101 12 [1,3,0,0,0,6,8,10,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204293 : Forces 13 101 12 [1,3,11,0,0,6,8,10,5,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step295138 : Forces 13 101 13 [1,3,0,11,0,6,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295139 : Forces 13 101 13 [1,3,12,11,0,6,8,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295140 : Forces 13 101 13 [1,3,0,11,12,6,8,10,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step295141 : Forces 13 101 13 [1,3,0,11,0,6,8,10,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step204294 : Forces 13 101 12 [1,3,0,11,0,6,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295139⟩, True.intro⟩, step295140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295142 : Forces 13 101 13 [1,3,0,0,11,6,8,10,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295143 : Forces 13 101 13 [1,3,12,0,11,6,8,10,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step295144 : Forces 13 101 13 [1,3,0,12,11,6,8,10,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step295145 : Forces 13 101 13 [1,3,0,0,11,6,8,10,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step204295 : Forces 13 101 12 [1,3,0,0,11,6,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step295142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295143⟩, step295144⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204296 : Forces 13 101 12 [1,3,0,0,0,6,8,10,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129455 : Forces 13 101 11 [1,3,0,0,0,6,8,10,5,0,7,2] [] Required := by
  refine splitGap ?_ step204292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204293⟩, step204294⟩, step204295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204297 : Forces 13 101 12 [1,3,0,0,0,6,8,0,5,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step204298 : Forces 13 101 12 [1,3,11,0,0,6,8,0,5,10,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step295146 : Forces 13 101 13 [1,3,0,11,0,6,8,0,5,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step295147 : Forces 13 101 13 [1,3,12,11,0,6,8,0,5,10,7,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step372862 : Forces 13 101 14 [1,3,0,11,12,6,8,0,5,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step372863 : Forces 13 101 14 [1,3,13,11,12,6,8,0,5,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step372864 : Forces 13 101 14 [1,3,0,11,12,6,8,13,5,10,7,2] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step295148 : Forces 13 101 13 [1,3,0,11,12,6,8,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step372862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295149 : Forces 13 101 13 [1,3,0,11,0,6,8,12,5,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step204299 : Forces 13 101 12 [1,3,0,11,0,6,8,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step295146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295147⟩, True.intro⟩, step295148⟩, True.intro⟩, True.intro⟩, step295149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204300 : Forces 13 101 12 [1,3,0,0,11,6,8,0,5,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step204301 : Forces 13 101 12 [1,3,0,0,0,6,8,11,5,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step129456 : Forces 13 101 11 [1,3,0,0,0,6,8,0,5,10,7,2] [] Required := by
  refine splitGap ?_ step204297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204298⟩, step204299⟩, step204300⟩, True.intro⟩, True.intro⟩, step204301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71344 : Forces 13 101 10 [1,3,0,0,0,6,8,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step129451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129452⟩, step129453⟩, step129454⟩, True.intro⟩, True.intro⟩, step129455⟩, True.intro⟩, step129456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33220 : Forces 13 101 9 [1,3,0,0,0,6,8,0,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71344
  decide +kernel

theorem step129457 : Forces 13 101 11 [1,3,0,0,0,6,0,8,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step129458 : Forces 13 101 11 [1,3,10,0,0,6,0,8,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step204302 : Forces 13 101 12 [1,3,0,10,0,6,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step295150 : Forces 13 101 13 [1,3,11,10,0,6,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step446133 : Forces 13 101 17 [1,3,11,10,12,6,0,8,5,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step446134 : Forces 13 101 17 [1,3,11,10,12,6,16,8,5,0,7,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step446135 : Forces 13 101 17 [1,3,11,10,12,6,0,8,5,16,7,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step437074 : Forces 13 101 16 [1,3,11,10,12,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step446133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446134⟩, True.intro⟩, True.intro⟩, step446135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415978 : Forces 13 101 15 [1,3,11,10,12,6,0,8,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step437074
  decide +kernel

theorem step372865 : Forces 13 101 14 [1,3,11,10,12,6,0,8,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step415978
  decide +kernel

theorem step295151 : Forces 13 101 13 [1,3,11,10,12,6,0,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372865
  decide +kernel

theorem step295152 : Forces 13 101 13 [1,3,11,10,0,6,12,8,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step295153 : Forces 13 101 13 [1,3,11,10,0,6,0,8,5,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step204303 : Forces 13 101 12 [1,3,11,10,0,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295151⟩, True.intro⟩, step295152⟩, True.intro⟩, True.intro⟩, step295153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295154 : Forces 13 101 13 [1,3,0,10,11,6,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415979 : Forces 13 101 15 [1,3,12,10,11,6,0,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415980 : Forces 13 101 15 [1,3,12,10,11,6,14,8,5,0,7,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step415981 : Forces 13 101 15 [1,3,12,10,11,6,0,8,5,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step372866 : Forces 13 101 14 [1,3,12,10,11,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415980⟩, True.intro⟩, True.intro⟩, step415981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295155 : Forces 13 101 13 [1,3,12,10,11,6,0,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372866
  decide +kernel

theorem step415982 : Forces 13 101 15 [1,3,0,10,11,6,12,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415983 : Forces 13 101 15 [1,3,14,10,11,6,12,8,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step415984 : Forces 13 101 15 [1,3,0,10,11,6,12,8,5,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step372867 : Forces 13 101 14 [1,3,0,10,11,6,12,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295156 : Forces 13 101 13 [1,3,0,10,11,6,12,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372867
  decide +kernel

theorem step295157 : Forces 13 101 13 [1,3,0,10,11,6,0,8,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204304 : Forces 13 101 12 [1,3,0,10,11,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295156⟩, True.intro⟩, True.intro⟩, step295157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295158 : Forces 13 101 13 [1,3,0,10,0,6,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295159 : Forces 13 101 13 [1,3,12,10,0,6,11,8,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step415985 : Forces 13 101 15 [1,3,0,10,12,6,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415986 : Forces 13 101 15 [1,3,14,10,12,6,11,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step415987 : Forces 13 101 15 [1,3,0,10,12,6,11,8,5,14,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step372868 : Forces 13 101 14 [1,3,0,10,12,6,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295160 : Forces 13 101 13 [1,3,0,10,12,6,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372868
  decide +kernel

theorem step295161 : Forces 13 101 13 [1,3,0,10,0,6,11,8,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204305 : Forces 13 101 12 [1,3,0,10,0,6,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295159⟩, True.intro⟩, step295160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204306 : Forces 13 101 12 [1,3,0,10,0,6,0,8,5,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step129459 : Forces 13 101 11 [1,3,0,10,0,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204303⟩, True.intro⟩, step204304⟩, True.intro⟩, step204305⟩, True.intro⟩, True.intro⟩, step204306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204307 : Forces 13 101 12 [1,3,0,0,10,6,0,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step295162 : Forces 13 101 13 [1,3,11,0,10,6,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step449700 : Forces 13 101 18 [1,3,11,12,10,6,0,8,5,0,7,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step449701 : Forces 13 101 18 [1,3,11,12,10,6,17,8,5,0,7,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step449702 : Forces 13 101 18 [1,3,11,12,10,6,0,8,5,17,7,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step446136 : Forces 13 101 17 [1,3,11,12,10,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step449700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449701⟩, True.intro⟩, True.intro⟩, step449702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437075 : Forces 13 101 16 [1,3,11,12,10,6,0,8,5,0,7,2] [] Required := by
  refine advance 4 6 ?_ step446136
  decide +kernel

theorem step415988 : Forces 13 101 15 [1,3,11,12,10,6,0,8,5,0,7,2] [] Required := by
  refine advance 0 3 ?_ step437075
  decide +kernel

theorem step372869 : Forces 13 101 14 [1,3,11,12,10,6,0,8,5,0,7,2] [] Required := by
  refine advance 1 3 ?_ step415988
  decide +kernel

theorem step295163 : Forces 13 101 13 [1,3,11,12,10,6,0,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372869
  decide +kernel

theorem step295164 : Forces 13 101 13 [1,3,11,0,10,6,12,8,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step295165 : Forces 13 101 13 [1,3,11,0,10,6,0,8,5,12,7,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step204308 : Forces 13 101 12 [1,3,11,0,10,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295163⟩, True.intro⟩, True.intro⟩, step295164⟩, True.intro⟩, True.intro⟩, step295165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295166 : Forces 13 101 13 [1,3,0,11,10,6,0,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step295167 : Forces 13 101 13 [1,3,12,11,10,6,0,8,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step415989 : Forces 13 101 15 [1,3,0,11,10,6,12,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415990 : Forces 13 101 15 [1,3,14,11,10,6,12,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415991 : Forces 13 101 15 [1,3,0,11,10,6,12,8,5,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step372870 : Forces 13 101 14 [1,3,0,11,10,6,12,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415990⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295168 : Forces 13 101 13 [1,3,0,11,10,6,12,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372870
  decide +kernel

theorem step295169 : Forces 13 101 13 [1,3,0,11,10,6,0,8,5,12,7,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step204309 : Forces 13 101 12 [1,3,0,11,10,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295168⟩, True.intro⟩, True.intro⟩, step295169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295170 : Forces 13 101 13 [1,3,0,0,10,6,11,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295171 : Forces 13 101 13 [1,3,12,0,10,6,11,8,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step415992 : Forces 13 101 15 [1,3,0,12,10,6,11,8,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415993 : Forces 13 101 15 [1,3,14,12,10,6,11,8,5,0,7,2] [] Required := by
  refine collision 0 4 5 9 30 ?_
  decide +kernel

theorem step415994 : Forces 13 101 15 [1,3,0,12,10,6,11,8,5,14,7,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step372871 : Forces 13 101 14 [1,3,0,12,10,6,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step415992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295172 : Forces 13 101 13 [1,3,0,12,10,6,11,8,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step372871
  decide +kernel

theorem step295173 : Forces 13 101 13 [1,3,0,0,10,6,11,8,5,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step204310 : Forces 13 101 12 [1,3,0,0,10,6,11,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295171⟩, step295172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204311 : Forces 13 101 12 [1,3,0,0,10,6,0,8,5,11,7,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step129460 : Forces 13 101 11 [1,3,0,0,10,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204308⟩, step204309⟩, True.intro⟩, True.intro⟩, step204310⟩, True.intro⟩, True.intro⟩, step204311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204312 : Forces 13 101 12 [1,3,0,0,0,6,10,8,5,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step204313 : Forces 13 101 12 [1,3,11,0,0,6,10,8,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step295174 : Forces 13 101 13 [1,3,0,11,0,6,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step295175 : Forces 13 101 13 [1,3,12,11,0,6,10,8,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step295176 : Forces 13 101 13 [1,3,0,11,12,6,10,8,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step295177 : Forces 13 101 13 [1,3,0,11,0,6,10,8,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step204314 : Forces 13 101 12 [1,3,0,11,0,6,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295175⟩, True.intro⟩, step295176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295178 : Forces 13 101 13 [1,3,0,0,11,6,10,8,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step295179 : Forces 13 101 13 [1,3,12,0,11,6,10,8,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step295180 : Forces 13 101 13 [1,3,0,12,11,6,10,8,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step295181 : Forces 13 101 13 [1,3,0,0,11,6,10,8,5,12,7,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step204315 : Forces 13 101 12 [1,3,0,0,11,6,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step295178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295179⟩, step295180⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204316 : Forces 13 101 12 [1,3,0,0,0,6,10,8,5,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step129461 : Forces 13 101 11 [1,3,0,0,0,6,10,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step204312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step204313⟩, step204314⟩, step204315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step204316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129462 : Forces 13 101 11 [1,3,0,0,0,6,0,8,5,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step71345 : Forces 13 101 10 [1,3,0,0,0,6,0,8,5,0,7,2] [] Required := by
  refine splitGap ?_ step129457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129458⟩, step129459⟩, step129460⟩, True.intro⟩, step129461⟩, True.intro⟩, True.intro⟩, step129462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33221 : Forces 13 101 9 [1,3,0,0,0,6,0,8,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71345
  decide +kernel

theorem step33222 : Forces 13 101 9 [1,3,0,0,0,6,0,0,5,8,7,2] [] Required := by
  refine priced 9 [(1,p 0xba641cc3cd24418820c2),(1,p 0x99e39cc34b1c318818c2),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step14666 : Forces 13 101 8 [1,3,0,0,0,6,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step33216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33217⟩, step33218⟩, step33219⟩, True.intro⟩, step33220⟩, step33221⟩, True.intro⟩, step33222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14667 : Forces 13 101 8 [1,3,0,0,0,0,6,0,5,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
