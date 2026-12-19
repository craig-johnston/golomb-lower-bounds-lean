import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60969 : Forces 13 101 10 [1,5,0,0,0,8,0,0,2,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step113662 : Forces 13 101 11 [1,5,9,0,0,8,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step181417 : Forces 13 101 12 [1,5,9,10,0,8,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step181418 : Forces 13 101 12 [1,5,9,10,11,8,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step181419 : Forces 13 101 12 [1,5,9,10,0,8,11,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step181420 : Forces 13 101 12 [1,5,9,10,0,8,0,11,2,0,3,4] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520992730f18a40a51852882942),(588,p 0x3262922d482649cc3c62902946),(1765,p 0x739c294a)] ?_
  decide +kernel

theorem step181421 : Forces 13 101 12 [1,5,9,10,0,8,0,0,2,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step113663 : Forces 13 101 11 [1,5,9,10,0,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181418⟩, True.intro⟩, step181419⟩, step181420⟩, True.intro⟩, step181421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181422 : Forces 13 101 12 [1,5,9,0,10,8,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181423 : Forces 13 101 12 [1,5,9,11,10,8,0,0,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269252 : Forces 13 101 13 [1,5,9,0,10,8,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358539 : Forces 13 101 14 [1,5,9,12,10,8,11,0,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358540 : Forces 13 101 14 [1,5,9,12,10,8,11,13,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358541 : Forces 13 101 14 [1,5,9,12,10,8,11,0,2,13,3,4] [] Required := by
  refine collision 3 5 8 12 22 ?_
  decide +kernel

theorem step269253 : Forces 13 101 13 [1,5,9,12,10,8,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step358539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358540⟩, True.intro⟩, step358541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269254 : Forces 13 101 13 [1,5,9,0,10,8,11,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269255 : Forces 13 101 13 [1,5,9,0,10,8,11,0,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181424 : Forces 13 101 12 [1,5,9,0,10,8,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269254⟩, True.intro⟩, step269255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269256 : Forces 13 101 13 [1,5,9,0,10,8,0,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step269257 : Forces 13 101 13 [1,5,9,12,10,8,0,11,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step445171 : Forces 13 101 17 [1,5,9,0,10,8,12,11,2,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445172 : Forces 13 101 17 [1,5,9,16,10,8,12,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step445173 : Forces 13 101 17 [1,5,9,0,10,8,12,11,2,16,3,4] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step434123 : Forces 13 101 16 [1,5,9,0,10,8,12,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step445171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408718 : Forces 13 101 15 [1,5,9,0,10,8,12,11,2,0,3,4] [] Required := by
  refine advance 0 3 ?_ step434123
  decide +kernel

theorem step358542 : Forces 13 101 14 [1,5,9,0,10,8,12,11,2,0,3,4] [] Required := by
  refine advance 1 3 ?_ step408718
  decide +kernel

theorem step269258 : Forces 13 101 13 [1,5,9,0,10,8,12,11,2,0,3,4] [] Required := by
  refine advance 7 9 ?_ step358542
  decide +kernel

theorem step269259 : Forces 13 101 13 [1,5,9,0,10,8,0,11,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181425 : Forces 13 101 12 [1,5,9,0,10,8,0,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269257⟩, True.intro⟩, True.intro⟩, step269258⟩, True.intro⟩, True.intro⟩, step269259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181426 : Forces 13 101 12 [1,5,9,0,10,8,0,0,2,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113664 : Forces 13 101 11 [1,5,9,0,10,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181423⟩, True.intro⟩, True.intro⟩, step181424⟩, step181425⟩, True.intro⟩, step181426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181427 : Forces 13 101 12 [1,5,9,0,0,8,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step269260 : Forces 13 101 13 [1,5,9,11,0,8,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269261 : Forces 13 101 13 [1,5,9,11,12,8,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step269262 : Forces 13 101 13 [1,5,9,11,0,8,10,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269263 : Forces 13 101 13 [1,5,9,11,0,8,10,0,2,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step181428 : Forces 13 101 12 [1,5,9,11,0,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269261⟩, True.intro⟩, True.intro⟩, step269262⟩, True.intro⟩, step269263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269264 : Forces 13 101 13 [1,5,9,0,11,8,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step358543 : Forces 13 101 14 [1,5,9,12,11,8,10,0,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358544 : Forces 13 101 14 [1,5,9,12,11,8,10,13,2,0,3,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step358545 : Forces 13 101 14 [1,5,9,12,11,8,10,0,2,13,3,4] [] Required := by
  refine collision 5 7 8 11 18 ?_
  decide +kernel

theorem step269265 : Forces 13 101 13 [1,5,9,12,11,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step358543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358544⟩, True.intro⟩, step358545⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269266 : Forces 13 101 13 [1,5,9,0,11,8,10,12,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step269267 : Forces 13 101 13 [1,5,9,0,11,8,10,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181429 : Forces 13 101 12 [1,5,9,0,11,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269266⟩, True.intro⟩, step269267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181430 : Forces 13 101 12 [1,5,9,0,0,8,10,11,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e58841842082102),(3,p 0x162108)] ?_
  decide +kernel

theorem step181431 : Forces 13 101 12 [1,5,9,0,0,8,10,0,2,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113665 : Forces 13 101 11 [1,5,9,0,0,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181428⟩, step181429⟩, True.intro⟩, True.intro⟩, step181430⟩, True.intro⟩, step181431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113666 : Forces 13 101 11 [1,5,9,0,0,8,0,10,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e68a41842082102),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step113667 : Forces 13 101 11 [1,5,9,0,0,8,0,0,2,10,3,4] [] Required := by
  refine collision 0 3 8 11 15 ?_
  decide +kernel

theorem step60970 : Forces 13 101 10 [1,5,9,0,0,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113663⟩, step113664⟩, True.intro⟩, step113665⟩, step113666⟩, True.intro⟩, step113667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113668 : Forces 13 101 11 [1,5,0,9,0,8,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181432 : Forces 13 101 12 [1,5,10,9,0,8,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step181433 : Forces 13 101 12 [1,5,10,9,11,8,0,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step181434 : Forces 13 101 12 [1,5,10,9,0,8,11,0,2,0,3,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step181435 : Forces 13 101 12 [1,5,10,9,0,8,0,11,2,0,3,4] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520992730f18a40a51852882942),(588,p 0x3262922d482649cc3c62902946),(1765,p 0x739c294a)] ?_
  decide +kernel

theorem step181436 : Forces 13 101 12 [1,5,10,9,0,8,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113669 : Forces 13 101 11 [1,5,10,9,0,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181433⟩, True.intro⟩, step181434⟩, step181435⟩, True.intro⟩, step181436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181437 : Forces 13 101 12 [1,5,0,9,10,8,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181438 : Forces 13 101 12 [1,5,11,9,10,8,0,0,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step181439 : Forces 13 101 12 [1,5,0,9,10,8,11,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269268 : Forces 13 101 13 [1,5,0,9,10,8,0,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step269269 : Forces 13 101 13 [1,5,12,9,10,8,0,11,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step269270 : Forces 13 101 13 [1,5,0,9,10,8,12,11,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269271 : Forces 13 101 13 [1,5,0,9,10,8,0,11,2,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step181440 : Forces 13 101 12 [1,5,0,9,10,8,0,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269270⟩, True.intro⟩, True.intro⟩, step269271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181441 : Forces 13 101 12 [1,5,0,9,10,8,0,0,2,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113670 : Forces 13 101 11 [1,5,0,9,10,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181439⟩, step181440⟩, True.intro⟩, step181441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181442 : Forces 13 101 12 [1,5,0,9,0,8,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step269272 : Forces 13 101 13 [1,5,11,9,0,8,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step269273 : Forces 13 101 13 [1,5,11,9,12,8,10,0,2,0,3,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step358546 : Forces 13 101 14 [1,5,11,9,0,8,10,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step358547 : Forces 13 101 14 [1,5,11,9,13,8,10,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step358548 : Forces 13 101 14 [1,5,11,9,0,8,10,12,2,13,3,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step269274 : Forces 13 101 13 [1,5,11,9,0,8,10,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269275 : Forces 13 101 13 [1,5,11,9,0,8,10,0,2,12,3,4] [] Required := by
  refine collision 0 3 8 11 17 ?_
  decide +kernel

theorem step181443 : Forces 13 101 12 [1,5,11,9,0,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269273⟩, True.intro⟩, True.intro⟩, step269274⟩, True.intro⟩, step269275⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269276 : Forces 13 101 13 [1,5,0,9,11,8,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269277 : Forces 13 101 13 [1,5,12,9,11,8,10,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step358549 : Forces 13 101 14 [1,5,0,9,11,8,10,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step358550 : Forces 13 101 14 [1,5,13,9,11,8,10,12,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step358551 : Forces 13 101 14 [1,5,0,9,11,8,10,12,2,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step269278 : Forces 13 101 13 [1,5,0,9,11,8,10,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269279 : Forces 13 101 13 [1,5,0,9,11,8,10,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181444 : Forces 13 101 12 [1,5,0,9,11,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269278⟩, True.intro⟩, step269279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269280 : Forces 13 101 13 [1,5,0,9,0,8,10,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269281 : Forces 13 101 13 [1,5,12,9,0,8,10,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step269282 : Forces 13 101 13 [1,5,0,9,12,8,10,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step269283 : Forces 13 101 13 [1,5,0,9,0,8,10,11,2,12,3,4] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step181445 : Forces 13 101 12 [1,5,0,9,0,8,10,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269281⟩, True.intro⟩, step269282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181446 : Forces 13 101 12 [1,5,0,9,0,8,10,0,2,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113671 : Forces 13 101 11 [1,5,0,9,0,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181443⟩, True.intro⟩, step181444⟩, True.intro⟩, True.intro⟩, step181445⟩, True.intro⟩, step181446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181447 : Forces 13 101 12 [1,5,0,9,0,8,0,10,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181448 : Forces 13 101 12 [1,5,11,9,0,8,0,10,2,0,3,4] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c520992730f18a40a51852882942),(588,p 0x3262922d482649cc3c62902946),(1765,p 0x739c294a)] ?_
  decide +kernel

theorem step358552 : Forces 13 101 14 [1,5,0,9,11,8,0,10,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step358553 : Forces 13 101 14 [1,5,13,9,11,8,0,10,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step408719 : Forces 13 101 15 [1,5,0,9,11,8,13,10,2,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step408720 : Forces 13 101 15 [1,5,14,9,11,8,13,10,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step408721 : Forces 13 101 15 [1,5,0,9,11,8,13,10,2,14,3,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step358554 : Forces 13 101 14 [1,5,0,9,11,8,13,10,2,0,3,4] [] Required := by
  refine splitGap ?_ step408719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358555 : Forces 13 101 14 [1,5,0,9,11,8,0,10,2,13,3,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step269284 : Forces 13 101 13 [1,5,0,9,11,8,0,10,2,0,3,4] [] Required := by
  refine splitGap ?_ step358552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358554⟩, True.intro⟩, True.intro⟩, step358555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181449 : Forces 13 101 12 [1,5,0,9,11,8,0,10,2,0,3,4] [] Required := by
  refine advance 7 9 ?_ step269284
  decide +kernel

theorem step181450 : Forces 13 101 12 [1,5,0,9,0,8,11,10,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x3262922d481e31482c418820c2),(1,p 0x529418c6)] ?_
  decide +kernel

theorem step181451 : Forces 13 101 12 [1,5,0,9,0,8,0,10,2,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113672 : Forces 13 101 11 [1,5,0,9,0,8,0,10,2,0,3,4] [] Required := by
  refine splitGap ?_ step181447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181448⟩, True.intro⟩, step181449⟩, True.intro⟩, step181450⟩, True.intro⟩, True.intro⟩, step181451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113673 : Forces 13 101 11 [1,5,0,9,0,8,0,0,2,10,3,4] [] Required := by
  refine priced 3 [(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step60971 : Forces 13 101 10 [1,5,0,9,0,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113669⟩, True.intro⟩, step113670⟩, True.intro⟩, step113671⟩, step113672⟩, True.intro⟩, step113673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113674 : Forces 13 101 11 [1,5,0,0,9,8,0,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step181452 : Forces 13 101 12 [1,5,10,0,9,8,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step181453 : Forces 13 101 12 [1,5,10,11,9,8,0,0,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0xc98a4974c939839ca)] ?_
  decide +kernel

theorem step269285 : Forces 13 101 13 [1,5,10,0,9,8,11,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269286 : Forces 13 101 13 [1,5,10,12,9,8,11,0,2,0,3,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step358556 : Forces 13 101 14 [1,5,10,0,9,8,11,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358557 : Forces 13 101 14 [1,5,10,13,9,8,11,12,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step358558 : Forces 13 101 14 [1,5,10,0,9,8,11,12,2,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step269287 : Forces 13 101 13 [1,5,10,0,9,8,11,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269288 : Forces 13 101 13 [1,5,10,0,9,8,11,0,2,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step181454 : Forces 13 101 12 [1,5,10,0,9,8,11,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269287⟩, True.intro⟩, step269288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269289 : Forces 13 101 13 [1,5,10,0,9,8,0,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step269290 : Forces 13 101 13 [1,5,10,12,9,8,0,11,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca),(2,p 0x39ce)] ?_
  decide +kernel

theorem step408722 : Forces 13 101 15 [1,5,10,0,9,8,12,11,2,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step408723 : Forces 13 101 15 [1,5,10,14,9,8,12,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step408724 : Forces 13 101 15 [1,5,10,0,9,8,12,11,2,14,3,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step358559 : Forces 13 101 14 [1,5,10,0,9,8,12,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step408722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269291 : Forces 13 101 13 [1,5,10,0,9,8,12,11,2,0,3,4] [] Required := by
  refine advance 7 9 ?_ step358559
  decide +kernel

theorem step269292 : Forces 13 101 13 [1,5,10,0,9,8,0,11,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181455 : Forces 13 101 12 [1,5,10,0,9,8,0,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269290⟩, True.intro⟩, True.intro⟩, step269291⟩, True.intro⟩, True.intro⟩, step269292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181456 : Forces 13 101 12 [1,5,10,0,9,8,0,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113675 : Forces 13 101 11 [1,5,10,0,9,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181453⟩, True.intro⟩, True.intro⟩, step181454⟩, step181455⟩, True.intro⟩, step181456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181457 : Forces 13 101 12 [1,5,0,10,9,8,0,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step181458 : Forces 13 101 12 [1,5,11,10,9,8,0,0,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step181459 : Forces 13 101 12 [1,5,0,10,9,8,11,0,2,0,3,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step269293 : Forces 13 101 13 [1,5,0,10,9,8,0,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step269294 : Forces 13 101 13 [1,5,12,10,9,8,0,11,2,0,3,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step269295 : Forces 13 101 13 [1,5,0,10,9,8,12,11,2,0,3,4] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269296 : Forces 13 101 13 [1,5,0,10,9,8,0,11,2,12,3,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step181460 : Forces 13 101 12 [1,5,0,10,9,8,0,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269295⟩, True.intro⟩, True.intro⟩, step269296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181461 : Forces 13 101 12 [1,5,0,10,9,8,0,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step113676 : Forces 13 101 11 [1,5,0,10,9,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181459⟩, step181460⟩, True.intro⟩, step181461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181462 : Forces 13 101 12 [1,5,0,0,9,8,10,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181463 : Forces 13 101 12 [1,5,11,0,9,8,10,0,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step269297 : Forces 13 101 13 [1,5,0,11,9,8,10,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269298 : Forces 13 101 13 [1,5,12,11,9,8,10,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step269299 : Forces 13 101 13 [1,5,0,11,9,8,10,12,2,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step269300 : Forces 13 101 13 [1,5,0,11,9,8,10,0,2,12,3,4] [] Required := by
  refine collision 4 6 8 11 17 ?_
  decide +kernel

theorem step181464 : Forces 13 101 12 [1,5,0,11,9,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269299⟩, True.intro⟩, step269300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269301 : Forces 13 101 13 [1,5,0,0,9,8,10,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step269302 : Forces 13 101 13 [1,5,12,0,9,8,10,11,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step269303 : Forces 13 101 13 [1,5,0,12,9,8,10,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step269304 : Forces 13 101 13 [1,5,0,0,9,8,10,11,2,12,3,4] [] Required := by
  refine collision 6 8 8 12 21 ?_
  decide +kernel

theorem step181465 : Forces 13 101 12 [1,5,0,0,9,8,10,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269302⟩, step269303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181466 : Forces 13 101 12 [1,5,0,0,9,8,10,0,2,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step113677 : Forces 13 101 11 [1,5,0,0,9,8,10,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181463⟩, step181464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181465⟩, True.intro⟩, step181466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181467 : Forces 13 101 12 [1,5,0,0,9,8,0,10,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step181468 : Forces 13 101 12 [1,5,11,0,9,8,0,10,2,0,3,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step181469 : Forces 13 101 12 [1,5,0,11,9,8,0,10,2,0,3,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c834518828c2),(370,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step181470 : Forces 13 101 12 [1,5,0,0,9,8,11,10,2,0,3,4] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f34518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step181471 : Forces 13 101 12 [1,5,0,0,9,8,0,10,2,11,3,4] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step113678 : Forces 13 101 11 [1,5,0,0,9,8,0,10,2,0,3,4] [] Required := by
  refine splitGap ?_ step181467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181468⟩, step181469⟩, True.intro⟩, True.intro⟩, step181470⟩, True.intro⟩, True.intro⟩, step181471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113679 : Forces 13 101 11 [1,5,0,0,9,8,0,0,2,10,3,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step60972 : Forces 13 101 10 [1,5,0,0,9,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113675⟩, step113676⟩, True.intro⟩, True.intro⟩, step113677⟩, step113678⟩, True.intro⟩, step113679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113680 : Forces 13 101 11 [1,5,0,0,0,8,9,0,2,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step181472 : Forces 13 101 12 [1,5,10,0,0,8,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step269305 : Forces 13 101 13 [1,5,10,11,0,8,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step358560 : Forces 13 101 14 [1,5,10,11,12,8,9,0,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step358561 : Forces 13 101 14 [1,5,10,11,12,8,9,13,2,0,3,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step358562 : Forces 13 101 14 [1,5,10,11,12,8,9,0,2,13,3,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step269306 : Forces 13 101 13 [1,5,10,11,12,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step358560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358561⟩, True.intro⟩, step358562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269307 : Forces 13 101 13 [1,5,10,11,0,8,9,12,2,0,3,4] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step269308 : Forces 13 101 13 [1,5,10,11,0,8,9,0,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181473 : Forces 13 101 12 [1,5,10,11,0,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269306⟩, True.intro⟩, True.intro⟩, step269307⟩, True.intro⟩, step269308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269309 : Forces 13 101 13 [1,5,10,0,11,8,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step269310 : Forces 13 101 13 [1,5,10,12,11,8,9,0,2,0,3,4] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step358563 : Forces 13 101 14 [1,5,10,0,11,8,9,12,2,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step358564 : Forces 13 101 14 [1,5,10,13,11,8,9,12,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step358565 : Forces 13 101 14 [1,5,10,0,11,8,9,12,2,13,3,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step269311 : Forces 13 101 13 [1,5,10,0,11,8,9,12,2,0,3,4] [] Required := by
  refine splitGap ?_ step358563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step358565⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269312 : Forces 13 101 13 [1,5,10,0,11,8,9,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181474 : Forces 13 101 12 [1,5,10,0,11,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269311⟩, True.intro⟩, step269312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269313 : Forces 13 101 13 [1,5,10,0,0,8,9,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step269314 : Forces 13 101 13 [1,5,10,12,0,8,9,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step269315 : Forces 13 101 13 [1,5,10,0,12,8,9,11,2,0,3,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step269316 : Forces 13 101 13 [1,5,10,0,0,8,9,11,2,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step181475 : Forces 13 101 12 [1,5,10,0,0,8,9,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269314⟩, step269315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181476 : Forces 13 101 12 [1,5,10,0,0,8,9,0,2,11,3,4] [] Required := by
  refine collision 0 3 8 11 16 ?_
  decide +kernel

theorem step113681 : Forces 13 101 11 [1,5,10,0,0,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181473⟩, step181474⟩, True.intro⟩, True.intro⟩, step181475⟩, True.intro⟩, step181476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181477 : Forces 13 101 12 [1,5,0,10,0,8,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step181478 : Forces 13 101 12 [1,5,11,10,0,8,9,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269317 : Forces 13 101 13 [1,5,0,10,11,8,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269318 : Forces 13 101 13 [1,5,12,10,11,8,9,0,2,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step269319 : Forces 13 101 13 [1,5,0,10,11,8,9,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step269320 : Forces 13 101 13 [1,5,0,10,11,8,9,0,2,12,3,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step181479 : Forces 13 101 12 [1,5,0,10,11,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269319⟩, True.intro⟩, step269320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269321 : Forces 13 101 13 [1,5,0,10,0,8,9,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step269322 : Forces 13 101 13 [1,5,12,10,0,8,9,11,2,0,3,4] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step269323 : Forces 13 101 13 [1,5,0,10,12,8,9,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step269324 : Forces 13 101 13 [1,5,0,10,0,8,9,11,2,12,3,4] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step181480 : Forces 13 101 12 [1,5,0,10,0,8,9,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269322⟩, True.intro⟩, step269323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181481 : Forces 13 101 12 [1,5,0,10,0,8,9,0,2,11,3,4] [] Required := by
  refine priced 3 [(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step113682 : Forces 13 101 11 [1,5,0,10,0,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181478⟩, True.intro⟩, step181479⟩, True.intro⟩, True.intro⟩, step181480⟩, True.intro⟩, step181481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181482 : Forces 13 101 12 [1,5,0,0,10,8,9,0,2,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181483 : Forces 13 101 12 [1,5,11,0,10,8,9,0,2,0,3,4] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step269325 : Forces 13 101 13 [1,5,0,11,10,8,9,0,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step269326 : Forces 13 101 13 [1,5,12,11,10,8,9,0,2,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step269327 : Forces 13 101 13 [1,5,0,11,10,8,9,12,2,0,3,4] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step269328 : Forces 13 101 13 [1,5,0,11,10,8,9,0,2,12,3,4] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step181484 : Forces 13 101 12 [1,5,0,11,10,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step269325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269327⟩, True.intro⟩, step269328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269329 : Forces 13 101 13 [1,5,0,0,10,8,9,11,2,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step269330 : Forces 13 101 13 [1,5,12,0,10,8,9,11,2,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step269331 : Forces 13 101 13 [1,5,0,12,10,8,9,11,2,0,3,4] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step269332 : Forces 13 101 13 [1,5,0,0,10,8,9,11,2,12,3,4] [] Required := by
  refine collision 5 7 8 11 17 ?_
  decide +kernel

theorem step181485 : Forces 13 101 12 [1,5,0,0,10,8,9,11,2,0,3,4] [] Required := by
  refine splitGap ?_ step269329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269330⟩, step269331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181486 : Forces 13 101 12 [1,5,0,0,10,8,9,0,2,11,3,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step113683 : Forces 13 101 11 [1,5,0,0,10,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step181482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181483⟩, step181484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181485⟩, True.intro⟩, step181486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113684 : Forces 13 101 11 [1,5,0,0,0,8,9,10,2,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x64c5245a903cd24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step113685 : Forces 13 101 11 [1,5,0,0,0,8,9,0,2,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step60973 : Forces 13 101 10 [1,5,0,0,0,8,9,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step113680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113681⟩, step113682⟩, step113683⟩, True.intro⟩, True.intro⟩, step113684⟩, True.intro⟩, step113685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60974 : Forces 13 101 10 [1,5,0,0,0,8,0,9,2,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc3cd2c418820c2),(2,p 0x739c59218c6)] ?_
  decide +kernel

theorem step60975 : Forces 13 101 10 [1,5,0,0,0,8,0,0,2,9,3,4] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28511 : Forces 13 101 9 [1,5,0,0,0,8,0,0,2,0,3,4] [] Required := by
  refine splitGap ?_ step60969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60970⟩, step60971⟩, step60972⟩, True.intro⟩, step60973⟩, step60974⟩, True.intro⟩, step60975⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
