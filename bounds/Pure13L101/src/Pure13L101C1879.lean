import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93998 : Forces 13 101 10 [3,1,0,0,0,8,0,0,6,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step93999 : Forces 13 101 10 [3,1,9,0,0,8,0,0,6,0,2,5] [] Required := by
  refine priced 10001 [(1667,p 0x192d492688e730d2c420c2104),(1666,p 0x14a5111ce7162108),(1667,p 0x111ce7162108),(1667,p 0x44739c294a)] ?_
  decide +kernel

theorem step158073 : Forces 13 101 11 [3,1,0,9,0,8,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158074 : Forces 13 101 11 [3,1,10,9,0,8,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step241418 : Forces 13 101 12 [3,1,0,9,10,8,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step241419 : Forces 13 101 12 [3,1,11,9,10,8,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step241420 : Forces 13 101 12 [3,1,0,9,10,8,11,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241421 : Forces 13 101 12 [3,1,0,9,10,8,0,11,6,0,2,5] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520992730839439c82c518828c2),(666,p 0x3262924c839839ca24418820c2)] ?_
  decide +kernel

theorem step241422 : Forces 13 101 12 [3,1,0,9,10,8,0,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158075 : Forces 13 101 11 [3,1,0,9,10,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241420⟩, step241421⟩, True.intro⟩, step241422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241423 : Forces 13 101 12 [3,1,0,9,0,8,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241424 : Forces 13 101 12 [3,1,11,9,0,8,10,0,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step336924 : Forces 13 101 13 [3,1,0,9,11,8,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336925 : Forces 13 101 13 [3,1,12,9,11,8,10,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step336926 : Forces 13 101 13 [3,1,0,9,11,8,10,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336927 : Forces 13 101 13 [3,1,0,9,11,8,10,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241425 : Forces 13 101 12 [3,1,0,9,11,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336926⟩, True.intro⟩, step336927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336928 : Forces 13 101 13 [3,1,0,9,0,8,10,11,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336929 : Forces 13 101 13 [3,1,12,9,0,8,10,11,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step336930 : Forces 13 101 13 [3,1,0,9,12,8,10,11,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336931 : Forces 13 101 13 [3,1,0,9,0,8,10,11,6,12,2,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step241426 : Forces 13 101 12 [3,1,0,9,0,8,10,11,6,0,2,5] [] Required := by
  refine splitGap ?_ step336928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336929⟩, True.intro⟩, step336930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241427 : Forces 13 101 12 [3,1,0,9,0,8,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158076 : Forces 13 101 11 [3,1,0,9,0,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241424⟩, True.intro⟩, step241425⟩, True.intro⟩, True.intro⟩, step241426⟩, True.intro⟩, step241427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158077 : Forces 13 101 11 [3,1,0,9,0,8,0,10,6,0,2,5] [] Required := by
  refine priced 17 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0x19314916a41324e61e31482c518820c2)] ?_
  decide +kernel

theorem step158078 : Forces 13 101 11 [3,1,0,9,0,8,0,0,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94000 : Forces 13 101 10 [3,1,0,9,0,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158074⟩, True.intro⟩, step158075⟩, True.intro⟩, step158076⟩, step158077⟩, True.intro⟩, step158078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158079 : Forces 13 101 11 [3,1,0,0,9,8,0,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step336932 : Forces 13 101 13 [3,1,10,0,9,8,0,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step336933 : Forces 13 101 13 [3,1,10,12,9,8,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step397544 : Forces 13 101 14 [3,1,10,0,9,8,12,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397545 : Forces 13 101 14 [3,1,10,13,9,8,12,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443456 : Forces 13 101 16 [3,1,10,0,9,8,12,13,6,0,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443457 : Forces 13 101 16 [3,1,10,15,9,8,12,13,6,0,2,5] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step443458 : Forces 13 101 16 [3,1,10,0,9,8,12,13,6,15,2,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step429690 : Forces 13 101 15 [3,1,10,0,9,8,12,13,6,0,2,5] [] Required := by
  refine splitGap ?_ step443456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397546 : Forces 13 101 14 [3,1,10,0,9,8,12,13,6,0,2,5] [] Required := by
  refine advance 0 3 ?_ step429690
  decide +kernel

theorem step397547 : Forces 13 101 14 [3,1,10,0,9,8,12,0,6,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step336934 : Forces 13 101 13 [3,1,10,0,9,8,12,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step397544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397546⟩, True.intro⟩, step397547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336935 : Forces 13 101 13 [3,1,10,0,9,8,0,12,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0xc98a48b520990730739468a41852082102)] ?_
  decide +kernel

theorem step336936 : Forces 13 101 13 [3,1,10,0,9,8,0,0,6,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step241428 : Forces 13 101 12 [3,1,10,0,9,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step336933⟩, True.intro⟩, True.intro⟩, step336934⟩, step336935⟩, True.intro⟩, step336936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158080 : Forces 13 101 11 [3,1,10,0,9,8,0,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step241428
  decide +kernel

theorem step241429 : Forces 13 101 12 [3,1,0,10,9,8,0,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step241430 : Forces 13 101 12 [3,1,11,10,9,8,0,0,6,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step241431 : Forces 13 101 12 [3,1,0,10,9,8,11,0,6,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step241432 : Forces 13 101 12 [3,1,0,10,9,8,0,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step241433 : Forces 13 101 12 [3,1,0,10,9,8,0,0,6,11,2,5] [] Required := by
  refine collision 3 5 8 11 19 ?_
  decide +kernel

theorem step158081 : Forces 13 101 11 [3,1,0,10,9,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241431⟩, step241432⟩, True.intro⟩, step241433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241434 : Forces 13 101 12 [3,1,0,0,9,8,10,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397548 : Forces 13 101 14 [3,1,11,0,9,8,10,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397549 : Forces 13 101 14 [3,1,11,13,9,8,10,0,6,0,2,5] [] Required := by
  refine priced 10000 [(667,p 0x64c524c928389418420a),(666,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step429691 : Forces 13 101 15 [3,1,11,0,9,8,10,13,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429692 : Forces 13 101 15 [3,1,11,14,9,8,10,13,6,0,2,5] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step429693 : Forces 13 101 15 [3,1,11,0,9,8,10,13,6,14,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step397550 : Forces 13 101 14 [3,1,11,0,9,8,10,13,6,0,2,5] [] Required := by
  refine splitGap ?_ step429691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397551 : Forces 13 101 14 [3,1,11,0,9,8,10,0,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336937 : Forces 13 101 13 [3,1,11,0,9,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step397548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397549⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397550⟩, True.intro⟩, step397551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241435 : Forces 13 101 12 [3,1,11,0,9,8,10,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336937
  decide +kernel

theorem step336938 : Forces 13 101 13 [3,1,0,11,9,8,10,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336939 : Forces 13 101 13 [3,1,12,11,9,8,10,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step336940 : Forces 13 101 13 [3,1,0,11,9,8,10,12,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step336941 : Forces 13 101 13 [3,1,0,11,9,8,10,0,6,12,2,5] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step241436 : Forces 13 101 12 [3,1,0,11,9,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336940⟩, True.intro⟩, step336941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241437 : Forces 13 101 12 [3,1,0,0,9,8,10,11,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step241438 : Forces 13 101 12 [3,1,0,0,9,8,10,0,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158082 : Forces 13 101 11 [3,1,0,0,9,8,10,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241435⟩, step241436⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241437⟩, True.intro⟩, step241438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241439 : Forces 13 101 12 [3,1,0,0,9,8,0,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step241440 : Forces 13 101 12 [3,1,11,0,9,8,0,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step241441 : Forces 13 101 12 [3,1,0,11,9,8,0,10,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step336942 : Forces 13 101 13 [3,1,0,0,9,8,11,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step336943 : Forces 13 101 13 [3,1,12,0,9,8,11,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step336944 : Forces 13 101 13 [3,1,0,12,9,8,11,10,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336945 : Forces 13 101 13 [3,1,0,0,9,8,11,10,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241442 : Forces 13 101 12 [3,1,0,0,9,8,11,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step336942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336943⟩, step336944⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241443 : Forces 13 101 12 [3,1,0,0,9,8,0,10,6,11,2,5] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step158083 : Forces 13 101 11 [3,1,0,0,9,8,0,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step241439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241440⟩, step241441⟩, True.intro⟩, True.intro⟩, step241442⟩, True.intro⟩, True.intro⟩, step241443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158084 : Forces 13 101 11 [3,1,0,0,9,8,0,0,6,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step94001 : Forces 13 101 10 [3,1,0,0,9,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158080⟩, step158081⟩, True.intro⟩, True.intro⟩, step158082⟩, step158083⟩, True.intro⟩, step158084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158085 : Forces 13 101 11 [3,1,0,0,0,8,9,0,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step158086 : Forces 13 101 11 [3,1,10,0,0,8,9,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e68841842082102),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step241444 : Forces 13 101 12 [3,1,0,10,0,8,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step241445 : Forces 13 101 12 [3,1,11,10,0,8,9,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e21061e3148)] ?_
  decide +kernel

theorem step336946 : Forces 13 101 13 [3,1,0,10,11,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336947 : Forces 13 101 13 [3,1,12,10,11,8,9,0,6,0,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c420c),(833,p 0x22420e)] ?_
  decide +kernel

theorem step336948 : Forces 13 101 13 [3,1,0,10,11,8,9,12,6,0,2,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step336949 : Forces 13 101 13 [3,1,0,10,11,8,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step241446 : Forces 13 101 12 [3,1,0,10,11,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336948⟩, True.intro⟩, step336949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241447 : Forces 13 101 12 [3,1,0,10,0,8,9,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241448 : Forces 13 101 12 [3,1,0,10,0,8,9,0,6,11,2,5] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step158087 : Forces 13 101 11 [3,1,0,10,0,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241445⟩, True.intro⟩, step241446⟩, True.intro⟩, True.intro⟩, step241447⟩, True.intro⟩, step241448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241449 : Forces 13 101 12 [3,1,0,0,10,8,9,0,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397552 : Forces 13 101 14 [3,1,11,0,10,8,9,0,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397553 : Forces 13 101 14 [3,1,11,13,10,8,9,0,6,0,2,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step429694 : Forces 13 101 15 [3,1,11,0,10,8,9,13,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429695 : Forces 13 101 15 [3,1,11,14,10,8,9,13,6,0,2,5] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step429696 : Forces 13 101 15 [3,1,11,0,10,8,9,13,6,14,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step397554 : Forces 13 101 14 [3,1,11,0,10,8,9,13,6,0,2,5] [] Required := by
  refine splitGap ?_ step429694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429695⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397555 : Forces 13 101 14 [3,1,11,0,10,8,9,0,6,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step336950 : Forces 13 101 13 [3,1,11,0,10,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step397552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397554⟩, True.intro⟩, step397555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241450 : Forces 13 101 12 [3,1,11,0,10,8,9,0,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step336950
  decide +kernel

theorem step336951 : Forces 13 101 13 [3,1,0,11,10,8,9,0,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step336952 : Forces 13 101 13 [3,1,12,11,10,8,9,0,6,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step336953 : Forces 13 101 13 [3,1,0,11,10,8,9,12,6,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step336954 : Forces 13 101 13 [3,1,0,11,10,8,9,0,6,12,2,5] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step241451 : Forces 13 101 12 [3,1,0,11,10,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step336951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336953⟩, True.intro⟩, step336954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241452 : Forces 13 101 12 [3,1,0,0,10,8,9,11,6,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step241453 : Forces 13 101 12 [3,1,0,0,10,8,9,0,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158088 : Forces 13 101 11 [3,1,0,0,10,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step241449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241450⟩, step241451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241452⟩, True.intro⟩, step241453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241454 : Forces 13 101 12 [3,1,0,0,0,8,9,10,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241455 : Forces 13 101 12 [3,1,11,0,0,8,9,10,6,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x1931491e68841842082102),(1,p 0x2d4a1a2108),(1,p 0x162108)] ?_
  decide +kernel

theorem step336955 : Forces 13 101 13 [3,1,0,11,0,8,9,10,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336956 : Forces 13 101 13 [3,1,12,11,0,8,9,10,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397556 : Forces 13 101 14 [3,1,0,11,12,8,9,10,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397557 : Forces 13 101 14 [3,1,13,11,12,8,9,10,6,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step397558 : Forces 13 101 14 [3,1,0,11,12,8,9,10,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336957 : Forces 13 101 13 [3,1,0,11,12,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step397556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336958 : Forces 13 101 13 [3,1,0,11,0,8,9,10,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step241456 : Forces 13 101 12 [3,1,0,11,0,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step336955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336956⟩, True.intro⟩, step336957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241457 : Forces 13 101 12 [3,1,0,0,11,8,9,10,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step241458 : Forces 13 101 12 [3,1,0,0,0,8,9,10,6,11,2,5] [] Required := by
  refine collision 6 8 8 11 19 ?_
  decide +kernel

theorem step158089 : Forces 13 101 11 [3,1,0,0,0,8,9,10,6,0,2,5] [] Required := by
  refine splitGap ?_ step241454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241455⟩, step241456⟩, step241457⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158090 : Forces 13 101 11 [3,1,0,0,0,8,9,0,6,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step94002 : Forces 13 101 10 [3,1,0,0,0,8,9,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step158085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158086⟩, step158087⟩, step158088⟩, True.intro⟩, True.intro⟩, step158089⟩, True.intro⟩, step158090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158091 : Forces 13 101 11 [3,1,0,0,0,8,0,9,6,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step158092 : Forces 13 101 11 [3,1,10,0,0,8,0,9,6,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x19314916a41324e61e68a41852082102),(1,p 0x16a50f1ce61a2108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step158093 : Forces 13 101 11 [3,1,0,10,0,8,0,9,6,0,2,5] [] Required := by
  refine priced 17 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0x19314916a41324e61e31482c518820c2)] ?_
  decide +kernel

theorem step241459 : Forces 13 101 12 [3,1,0,0,10,8,0,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step241460 : Forces 13 101 12 [3,1,11,0,10,8,0,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step241461 : Forces 13 101 12 [3,1,0,11,10,8,0,9,6,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step336959 : Forces 13 101 13 [3,1,0,0,10,8,11,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429697 : Forces 13 101 15 [3,1,12,0,10,8,11,9,6,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429698 : Forces 13 101 15 [3,1,12,14,10,8,11,9,6,0,2,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step429699 : Forces 13 101 15 [3,1,12,0,10,8,11,9,6,14,2,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step397559 : Forces 13 101 14 [3,1,12,0,10,8,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step429697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336960 : Forces 13 101 13 [3,1,12,0,10,8,11,9,6,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397559
  decide +kernel

theorem step336961 : Forces 13 101 13 [3,1,0,12,10,8,11,9,6,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step336962 : Forces 13 101 13 [3,1,0,0,10,8,11,9,6,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step241462 : Forces 13 101 12 [3,1,0,0,10,8,11,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step336959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336960⟩, step336961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241463 : Forces 13 101 12 [3,1,0,0,10,8,0,9,6,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step158094 : Forces 13 101 11 [3,1,0,0,10,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step241459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241460⟩, step241461⟩, True.intro⟩, True.intro⟩, step241462⟩, True.intro⟩, True.intro⟩, step241463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241464 : Forces 13 101 12 [3,1,0,0,0,8,10,9,6,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step241465 : Forces 13 101 12 [3,1,11,0,0,8,10,9,6,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step336963 : Forces 13 101 13 [3,1,0,11,0,8,10,9,6,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step336964 : Forces 13 101 13 [3,1,12,11,0,8,10,9,6,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step397560 : Forces 13 101 14 [3,1,0,11,12,8,10,9,6,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397561 : Forces 13 101 14 [3,1,13,11,12,8,10,9,6,0,2,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step397562 : Forces 13 101 14 [3,1,0,11,12,8,10,9,6,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step336965 : Forces 13 101 13 [3,1,0,11,12,8,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step397560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step336966 : Forces 13 101 13 [3,1,0,11,0,8,10,9,6,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step241466 : Forces 13 101 12 [3,1,0,11,0,8,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step336963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step336964⟩, True.intro⟩, step336965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step336966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step241467 : Forces 13 101 12 [3,1,0,0,11,8,10,9,6,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step241468 : Forces 13 101 12 [3,1,0,0,0,8,10,9,6,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158095 : Forces 13 101 11 [3,1,0,0,0,8,10,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step241464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step241465⟩, step241466⟩, step241467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step241468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158096 : Forces 13 101 11 [3,1,0,0,0,8,0,9,6,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step94003 : Forces 13 101 10 [3,1,0,0,0,8,0,9,6,0,2,5] [] Required := by
  refine splitGap ?_ step158091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158092⟩, step158093⟩, step158094⟩, True.intro⟩, step158095⟩, True.intro⟩, True.intro⟩, step158096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94004 : Forces 13 101 10 [3,1,0,0,0,8,0,0,6,9,2,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45809 : Forces 13 101 9 [3,1,0,0,0,8,0,0,6,0,2,5] [] Required := by
  refine splitGap ?_ step93998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93999⟩, step94000⟩, step94001⟩, True.intro⟩, step94002⟩, step94003⟩, True.intro⟩, step94004⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
