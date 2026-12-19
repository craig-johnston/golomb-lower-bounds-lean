import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31041 : Forces 13 101 9 [1,0,0,0,0,4,7,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812938949889e5962882),(1,p 0x32c92940949c79a4922082),(1,p 0x194c94a069638e1882)] ?_
  decide +kernel

theorem step120698 : Forces 13 101 11 [1,8,0,0,0,4,7,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step120699 : Forces 13 101 11 [1,8,10,0,0,4,7,6,0,0,2,3] [] Required := by
  refine priced 2 [(1,p 0x174c94a06922106)] ?_
  decide +kernel

theorem step280462 : Forces 13 101 13 [1,8,0,10,0,4,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step411620 : Forces 13 101 15 [1,8,12,10,0,4,7,6,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step411621 : Forces 13 101 15 [1,8,12,10,14,4,7,6,0,0,2,3] [] Required := by
  refine collision 0 4 4 8 31 ?_
  decide +kernel

theorem step411622 : Forces 13 101 15 [1,8,12,10,0,4,7,6,14,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step411623 : Forces 13 101 15 [1,8,12,10,0,4,7,6,0,14,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step364059 : Forces 13 101 14 [1,8,12,10,0,4,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step411620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411621⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411622⟩, step411623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280463 : Forces 13 101 13 [1,8,12,10,0,4,7,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364059
  decide +kernel

theorem step280464 : Forces 13 101 13 [1,8,0,10,12,4,7,6,0,0,2,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844718838c2),(1041,p 0xca64a501c318818c2),(209,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step280465 : Forces 13 101 13 [1,8,0,10,0,4,7,6,12,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520628e31462641483c618830c2),(435,p 0x3262922d4822394824418820c2),(1739,p 0x18c6)] ?_
  decide +kernel

theorem step280466 : Forces 13 101 13 [1,8,0,10,0,4,7,6,0,12,2,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step192289 : Forces 13 101 12 [1,8,0,10,0,4,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280463⟩, True.intro⟩, step280464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280465⟩, step280466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120700 : Forces 13 101 11 [1,8,0,10,0,4,7,6,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192289
  decide +kernel

theorem step120701 : Forces 13 101 11 [1,8,0,0,10,4,7,6,0,0,2,3] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e25261292913c618830c2),(186,p 0x1964c4a0624e252612929134518828c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step120702 : Forces 13 101 11 [1,8,0,0,0,4,7,6,10,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x64c5245a9044d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step120703 : Forces 13 101 11 [1,8,0,0,0,4,7,6,0,10,2,3] [] Required := by
  refine priced 8 [(1,p 0x2a4a5034b1c318818c2),(1,p 0x264a5034b1c318818c2),(1,p 0x4c94a069218c6),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step65737 : Forces 13 101 10 [1,8,0,0,0,4,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step120698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120699⟩, step120700⟩, step120701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step120702⟩, step120703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31042 : Forces 13 101 9 [1,8,0,0,0,4,7,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65737
  decide +kernel

theorem step31043 : Forces 13 101 9 [1,0,8,0,0,4,7,6,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0x32c98940c49c624c4d120831e3882),(98,p 0x32c98940c49c624c4d120831a3082),(588,p 0x194c94a04a4e34910830e1882),(785,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step65738 : Forces 13 101 10 [1,0,0,8,0,4,7,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step280467 : Forces 13 101 13 [1,9,0,8,0,4,7,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step411624 : Forces 13 101 15 [1,9,12,8,0,4,7,6,0,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step411625 : Forces 13 101 15 [1,9,12,8,14,4,7,6,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step411626 : Forces 13 101 15 [1,9,12,8,0,4,7,6,14,0,2,3] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step411627 : Forces 13 101 15 [1,9,12,8,0,4,7,6,0,14,2,3] [] Required := by
  refine priced 4 [(1,p 0x1325281a2948),(1,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step364060 : Forces 13 101 14 [1,9,12,8,0,4,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step411624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411626⟩, step411627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280468 : Forces 13 101 13 [1,9,12,8,0,4,7,6,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step364060
  decide +kernel

theorem step280469 : Forces 13 101 13 [1,9,0,8,12,4,7,6,0,0,2,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a4844718838c2),(1041,p 0xca64a501c318818c2),(209,p 0x194c94a018c6)] ?_
  decide +kernel

theorem step280470 : Forces 13 101 13 [1,9,0,8,0,4,7,6,12,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520628e31462641483c618830c2),(435,p 0x3262922d4822394824418820c2),(1739,p 0x18c6)] ?_
  decide +kernel

theorem step280471 : Forces 13 101 13 [1,9,0,8,0,4,7,6,0,12,2,3] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step192290 : Forces 13 101 12 [1,9,0,8,0,4,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step280467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280468⟩, True.intro⟩, step280469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280470⟩, step280471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120704 : Forces 13 101 11 [1,9,0,8,0,4,7,6,0,0,2,3] [] Required := by
  refine advance 5 7 ?_ step192290
  decide +kernel

theorem step65739 : Forces 13 101 10 [1,9,0,8,0,4,7,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120704
  decide +kernel

theorem step65740 : Forces 13 101 10 [1,0,9,8,0,4,7,6,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step65741 : Forces 13 101 10 [1,0,0,8,9,4,7,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step65742 : Forces 13 101 10 [1,0,0,8,0,4,7,6,9,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step65743 : Forces 13 101 10 [1,0,0,8,0,4,7,6,0,9,2,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step31044 : Forces 13 101 9 [1,0,0,8,0,4,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step65738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65739⟩, step65740⟩, True.intro⟩, step65741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step65742⟩, step65743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31045 : Forces 13 101 9 [1,0,0,0,8,4,7,6,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31046 : Forces 13 101 9 [1,0,0,0,0,4,7,6,8,0,2,3] [] Required := by
  refine priced 9998 [(38,p 0x326292314818a38c518ca699e3882),(385,p 0x64c52489a4922082),(846,p 0x64c52479a4922082),(385,p 0x64b52479a48e1882),(308,p 0x69238a1082)] ?_
  decide +kernel

theorem step31047 : Forces 13 101 9 [1,0,0,0,0,4,7,6,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step14141 : Forces 13 101 8 [1,0,0,0,0,4,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step31041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31042⟩, step31043⟩, step31044⟩, step31045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31046⟩, step31047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31048 : Forces 13 101 9 [1,0,0,0,0,4,0,6,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904c939889e5962882),(1,p 0x3262924c839879a4922082),(1,p 0x629444739869638e1882)] ?_
  decide +kernel

theorem step120705 : Forces 13 101 11 [1,8,0,0,0,4,0,6,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step192291 : Forces 13 101 12 [1,8,10,0,0,4,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280472 : Forces 13 101 13 [1,8,10,11,0,4,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step411628 : Forces 13 101 15 [1,8,10,11,12,4,0,6,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411629 : Forces 13 101 15 [1,8,10,11,12,4,14,6,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step411630 : Forces 13 101 15 [1,8,10,11,12,4,0,6,7,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364061 : Forces 13 101 14 [1,8,10,11,12,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step411628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411629⟩, True.intro⟩, True.intro⟩, step411630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280473 : Forces 13 101 13 [1,8,10,11,12,4,0,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364061
  decide +kernel

theorem step280474 : Forces 13 101 13 [1,8,10,11,0,4,12,6,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step280475 : Forces 13 101 13 [1,8,10,11,0,4,0,6,7,12,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step192292 : Forces 13 101 12 [1,8,10,11,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280473⟩, True.intro⟩, step280474⟩, True.intro⟩, True.intro⟩, step280475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280476 : Forces 13 101 13 [1,8,10,0,11,4,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step411631 : Forces 13 101 15 [1,8,10,12,11,4,0,6,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411632 : Forces 13 101 15 [1,8,10,12,11,4,14,6,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step411633 : Forces 13 101 15 [1,8,10,12,11,4,0,6,7,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364062 : Forces 13 101 14 [1,8,10,12,11,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step411631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411632⟩, True.intro⟩, True.intro⟩, step411633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280477 : Forces 13 101 13 [1,8,10,12,11,4,0,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364062
  decide +kernel

theorem step280478 : Forces 13 101 13 [1,8,10,0,11,4,12,6,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step280479 : Forces 13 101 13 [1,8,10,0,11,4,0,6,7,12,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step192293 : Forces 13 101 12 [1,8,10,0,11,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280477⟩, True.intro⟩, True.intro⟩, step280478⟩, True.intro⟩, True.intro⟩, step280479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280480 : Forces 13 101 13 [1,8,10,0,0,4,11,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step411634 : Forces 13 101 15 [1,8,10,12,0,4,11,6,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step411635 : Forces 13 101 15 [1,8,10,12,14,4,11,6,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step411636 : Forces 13 101 15 [1,8,10,12,0,4,11,6,7,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364063 : Forces 13 101 14 [1,8,10,12,0,4,11,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step411634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280481 : Forces 13 101 13 [1,8,10,12,0,4,11,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364063
  decide +kernel

theorem step411637 : Forces 13 101 15 [1,8,10,0,12,4,11,6,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step411638 : Forces 13 101 15 [1,8,10,14,12,4,11,6,7,0,2,3] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step411639 : Forces 13 101 15 [1,8,10,0,12,4,11,6,7,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step364064 : Forces 13 101 14 [1,8,10,0,12,4,11,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step411637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280482 : Forces 13 101 13 [1,8,10,0,12,4,11,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364064
  decide +kernel

theorem step280483 : Forces 13 101 13 [1,8,10,0,0,4,11,6,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192294 : Forces 13 101 12 [1,8,10,0,0,4,11,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280481⟩, step280482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192295 : Forces 13 101 12 [1,8,10,0,0,4,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120706 : Forces 13 101 11 [1,8,10,0,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step192291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192292⟩, step192293⟩, True.intro⟩, step192294⟩, True.intro⟩, True.intro⟩, step192295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192296 : Forces 13 101 12 [1,8,0,10,0,4,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step280484 : Forces 13 101 13 [1,8,11,10,0,4,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step411640 : Forces 13 101 15 [1,8,11,10,12,4,0,6,7,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step411641 : Forces 13 101 15 [1,8,11,10,12,4,14,6,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step411642 : Forces 13 101 15 [1,8,11,10,12,4,0,6,7,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step364065 : Forces 13 101 14 [1,8,11,10,12,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step411640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411641⟩, True.intro⟩, True.intro⟩, step411642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280485 : Forces 13 101 13 [1,8,11,10,12,4,0,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364065
  decide +kernel

theorem step280486 : Forces 13 101 13 [1,8,11,10,0,4,12,6,7,0,2,3] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step280487 : Forces 13 101 13 [1,8,11,10,0,4,0,6,7,12,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step192297 : Forces 13 101 12 [1,8,11,10,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280485⟩, True.intro⟩, step280486⟩, True.intro⟩, True.intro⟩, step280487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280488 : Forces 13 101 13 [1,8,0,10,11,4,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step280489 : Forces 13 101 13 [1,8,12,10,11,4,0,6,7,0,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step280490 : Forces 13 101 13 [1,8,0,10,11,4,12,6,7,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step280491 : Forces 13 101 13 [1,8,0,10,11,4,0,6,7,12,2,3] [] Required := by
  refine collision 3 5 8 11 21 ?_
  decide +kernel

theorem step192298 : Forces 13 101 12 [1,8,0,10,11,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280490⟩, True.intro⟩, True.intro⟩, step280491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280492 : Forces 13 101 13 [1,8,0,10,0,4,11,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step280493 : Forces 13 101 13 [1,8,12,10,0,4,11,6,7,0,2,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step280494 : Forces 13 101 13 [1,8,0,10,12,4,11,6,7,0,2,3] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c3c618830c2),(435,p 0x64c5245a9024418820c2),(1739,p 0x18c6)] ?_
  decide +kernel

theorem step280495 : Forces 13 101 13 [1,8,0,10,0,4,11,6,7,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step192299 : Forces 13 101 12 [1,8,0,10,0,4,11,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step280493⟩, True.intro⟩, step280494⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192300 : Forces 13 101 12 [1,8,0,10,0,4,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120707 : Forces 13 101 11 [1,8,0,10,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step192296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192297⟩, True.intro⟩, step192298⟩, True.intro⟩, step192299⟩, True.intro⟩, True.intro⟩, step192300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192301 : Forces 13 101 12 [1,8,0,0,10,4,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step280496 : Forces 13 101 13 [1,8,11,0,10,4,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step435592 : Forces 13 101 16 [1,8,11,12,10,4,0,6,7,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step435593 : Forces 13 101 16 [1,8,11,12,10,4,15,6,7,0,2,3] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step435594 : Forces 13 101 16 [1,8,11,12,10,4,0,6,7,15,2,3] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step411643 : Forces 13 101 15 [1,8,11,12,10,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step435592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435593⟩, True.intro⟩, True.intro⟩, step435594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364066 : Forces 13 101 14 [1,8,11,12,10,4,0,6,7,0,2,3] [] Required := by
  refine advance 4 6 ?_ step411643
  decide +kernel

theorem step280497 : Forces 13 101 13 [1,8,11,12,10,4,0,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step364066
  decide +kernel

theorem step280498 : Forces 13 101 13 [1,8,11,0,10,4,12,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52078c41842082102)] ?_
  decide +kernel

theorem step280499 : Forces 13 101 13 [1,8,11,0,10,4,0,6,7,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step192302 : Forces 13 101 12 [1,8,11,0,10,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280497⟩, True.intro⟩, True.intro⟩, step280498⟩, True.intro⟩, True.intro⟩, step280499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192303 : Forces 13 101 12 [1,8,0,11,10,4,0,6,7,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c834518828c2),(555,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step192304 : Forces 13 101 12 [1,8,0,0,10,4,11,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step192305 : Forces 13 101 12 [1,8,0,0,10,4,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120708 : Forces 13 101 11 [1,8,0,0,10,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step192301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192302⟩, step192303⟩, True.intro⟩, True.intro⟩, step192304⟩, True.intro⟩, True.intro⟩, step192305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192306 : Forces 13 101 12 [1,8,0,0,0,4,10,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step192307 : Forces 13 101 12 [1,8,11,0,0,4,10,6,7,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step192308 : Forces 13 101 12 [1,8,0,11,0,4,10,6,7,0,2,3] [] Required := by
  refine priced 5001 [(238,p 0xc98a48c520628e31462649483c618830c2),(159,p 0x326292314822314824418820c2)] ?_
  decide +kernel

theorem step192309 : Forces 13 101 12 [1,8,0,0,11,4,10,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a40d2c418820c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step192310 : Forces 13 101 12 [1,8,0,0,0,4,10,6,7,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step120709 : Forces 13 101 11 [1,8,0,0,0,4,10,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step192306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step192307⟩, step192308⟩, step192309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step192310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120710 : Forces 13 101 11 [1,8,0,0,0,4,0,6,7,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step65744 : Forces 13 101 10 [1,8,0,0,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step120705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120706⟩, step120707⟩, step120708⟩, True.intro⟩, step120709⟩, True.intro⟩, True.intro⟩, step120710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31049 : Forces 13 101 9 [1,8,0,0,0,4,0,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step65744
  decide +kernel

theorem step65745 : Forces 13 101 10 [1,0,8,0,0,4,0,6,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step192311 : Forces 13 101 12 [1,9,8,0,0,4,0,6,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step280500 : Forces 13 101 13 [1,9,8,11,0,4,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step280501 : Forces 13 101 13 [1,9,8,11,12,4,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280502 : Forces 13 101 13 [1,9,8,11,0,4,12,6,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step280503 : Forces 13 101 13 [1,9,8,11,0,4,0,6,7,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192312 : Forces 13 101 12 [1,9,8,11,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step280501⟩, True.intro⟩, step280502⟩, True.intro⟩, True.intro⟩, step280503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step280504 : Forces 13 101 13 [1,9,8,0,11,4,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step280505 : Forces 13 101 13 [1,9,8,12,11,4,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step280506 : Forces 13 101 13 [1,9,8,0,11,4,12,6,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step280507 : Forces 13 101 13 [1,9,8,0,11,4,0,6,7,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step192313 : Forces 13 101 12 [1,9,8,0,11,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step280504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step280505⟩, True.intro⟩, True.intro⟩, step280506⟩, True.intro⟩, True.intro⟩, step280507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192314 : Forces 13 101 12 [1,9,8,0,0,4,11,6,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step192315 : Forces 13 101 12 [1,9,8,0,0,4,0,6,7,11,2,3] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step120711 : Forces 13 101 11 [1,9,8,0,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step192311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step192312⟩, step192313⟩, True.intro⟩, step192314⟩, True.intro⟩, True.intro⟩, step192315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65746 : Forces 13 101 10 [1,9,8,0,0,4,0,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step120711
  decide +kernel

theorem step65747 : Forces 13 101 10 [1,0,8,9,0,4,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e622394818a3122082)] ?_
  decide +kernel

theorem step65748 : Forces 13 101 10 [1,0,8,0,9,4,0,6,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step65749 : Forces 13 101 10 [1,0,8,0,0,4,9,6,7,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step65750 : Forces 13 101 10 [1,0,8,0,0,4,0,6,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step31050 : Forces 13 101 9 [1,0,8,0,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step65745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step65746⟩, True.intro⟩, step65747⟩, step65748⟩, True.intro⟩, step65749⟩, True.intro⟩, True.intro⟩, step65750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31051 : Forces 13 101 9 [1,0,0,8,0,4,0,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step31052 : Forces 13 101 9 [1,0,0,0,8,4,0,6,7,0,2,3] [] Required := by
  refine priced 10001 [(370,p 0x32629231482649cc24e5226962882),(649,p 0x32629231482649cc20e51a6922082),(92,p 0x32629231482649cc20e51a48e1882),(741,p 0x38a1082)] ?_
  decide +kernel

theorem step31053 : Forces 13 101 9 [1,0,0,0,0,4,8,6,7,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31054 : Forces 13 101 9 [1,0,0,0,0,4,0,6,7,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step14142 : Forces 13 101 8 [1,0,0,0,0,4,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step31048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31049⟩, step31050⟩, step31051⟩, step31052⟩, True.intro⟩, step31053⟩, True.intro⟩, True.intro⟩, step31054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31055 : Forces 13 101 9 [1,0,0,0,0,4,0,6,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step31056 : Forces 13 101 9 [1,8,0,0,0,4,0,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step120712 : Forces 13 101 11 [1,0,8,0,0,4,0,6,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step364067 : Forces 13 101 14 [1,10,8,0,0,4,0,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step411644 : Forces 13 101 15 [1,10,8,13,0,4,0,6,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step411645 : Forces 13 101 15 [1,10,8,13,14,4,0,6,0,7,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step411646 : Forces 13 101 15 [1,10,8,13,0,4,14,6,0,7,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step411647 : Forces 13 101 15 [1,10,8,13,0,4,0,6,14,7,2,3] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step364068 : Forces 13 101 14 [1,10,8,13,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step411644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411645⟩, True.intro⟩, step411646⟩, True.intro⟩, step411647⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411648 : Forces 13 101 15 [1,10,8,0,13,4,0,6,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step435595 : Forces 13 101 16 [1,10,8,14,13,4,0,6,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435596 : Forces 13 101 16 [1,10,8,14,13,4,15,6,0,7,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step435597 : Forces 13 101 16 [1,10,8,14,13,4,0,6,15,7,2,3] [] Required := by
  refine collision 3 5 8 12 27 ?_
  decide +kernel

theorem step411649 : Forces 13 101 15 [1,10,8,14,13,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step435595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435596⟩, True.intro⟩, step435597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411650 : Forces 13 101 15 [1,10,8,0,13,4,14,6,0,7,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step411651 : Forces 13 101 15 [1,10,8,0,13,4,0,6,14,7,2,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102)] ?_
  decide +kernel

theorem step364069 : Forces 13 101 14 [1,10,8,0,13,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step411648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411649⟩, True.intro⟩, True.intro⟩, step411650⟩, True.intro⟩, step411651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364070 : Forces 13 101 14 [1,10,8,0,0,4,13,6,0,7,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step364071 : Forces 13 101 14 [1,10,8,0,0,4,0,6,13,7,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step280508 : Forces 13 101 13 [1,10,8,0,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step364067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364068⟩, step364069⟩, True.intro⟩, step364070⟩, True.intro⟩, step364071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192316 : Forces 13 101 12 [1,10,8,0,0,4,0,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step280508
  decide +kernel

theorem step120713 : Forces 13 101 11 [1,10,8,0,0,4,0,6,0,7,2,3] [] Required := by
  refine advance 0 2 ?_ step192316
  decide +kernel

theorem step192317 : Forces 13 101 12 [1,0,8,10,0,4,0,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step192318 : Forces 13 101 12 [1,11,8,10,0,4,0,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step192319 : Forces 13 101 12 [1,0,8,10,11,4,0,6,0,7,2,3] [] Required := by
  refine priced 6 [(1,p 0x1929282241cc20e5122082)] ?_
  decide +kernel

theorem step192320 : Forces 13 101 12 [1,0,8,10,0,4,11,6,0,7,2,3] [] Required := by
  refine priced 10000 [(588,p 0x64c4a04a4e252622394818a3122082),(294,p 0x64c4a04a4e252622314818a3122082),(1177,p 0x4a5218a50e1882)] ?_
  decide +kernel

theorem step192321 : Forces 13 101 12 [1,0,8,10,0,4,0,6,11,7,2,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step120714 : Forces 13 101 11 [1,0,8,10,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step192317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192318⟩, True.intro⟩, True.intro⟩, step192319⟩, True.intro⟩, step192320⟩, True.intro⟩, step192321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120715 : Forces 13 101 11 [1,0,8,0,10,4,0,6,0,7,2,3] [] Required := by
  refine priced 9999 [(882,p 0xc98941320e610728d1883122082),(294,p 0xc94941120e60e728d10830e1882),(295,p 0x25292239cc10840a1082),(1470,p 0x39ce10840a1082)] ?_
  decide +kernel

theorem step120716 : Forces 13 101 11 [1,0,8,0,0,4,10,6,0,7,2,3] [] Required := by
  refine priced 9998 [(694,p 0xc98940a49c4a4c44f1883122082),(139,p 0x64b4a04a4e44f1883122082),(1250,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step120717 : Forces 13 101 11 [1,0,8,0,0,4,0,6,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step65751 : Forces 13 101 10 [1,0,8,0,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step120712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120713⟩, True.intro⟩, step120714⟩, step120715⟩, True.intro⟩, step120716⟩, True.intro⟩, step120717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31057 : Forces 13 101 9 [1,0,8,0,0,4,0,6,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65751
  decide +kernel

theorem step120718 : Forces 13 101 11 [1,0,0,8,0,4,0,6,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step364072 : Forces 13 101 14 [1,10,0,8,0,4,0,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step411652 : Forces 13 101 15 [1,10,13,8,0,4,0,6,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step435598 : Forces 13 101 16 [1,10,13,8,14,4,0,6,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step435599 : Forces 13 101 16 [1,10,13,8,14,4,15,6,0,7,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step435600 : Forces 13 101 16 [1,10,13,8,14,4,0,6,15,7,2,3] [] Required := by
  refine collision 0 3 8 11 24 ?_
  decide +kernel

theorem step411653 : Forces 13 101 15 [1,10,13,8,14,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step435598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435599⟩, True.intro⟩, step435600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411654 : Forces 13 101 15 [1,10,13,8,0,4,14,6,0,7,2,3] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step411655 : Forces 13 101 15 [1,10,13,8,0,4,0,6,14,7,2,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step364073 : Forces 13 101 14 [1,10,13,8,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step411652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411653⟩, True.intro⟩, step411654⟩, True.intro⟩, step411655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411656 : Forces 13 101 15 [1,10,0,8,13,4,0,6,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step411657 : Forces 13 101 15 [1,10,14,8,13,4,0,6,0,7,2,3] [] Required := by
  refine collision 0 3 3 6 25 ?_
  decide +kernel

theorem step435601 : Forces 13 101 16 [1,10,0,8,13,4,14,6,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435602 : Forces 13 101 16 [1,10,15,8,13,4,14,6,0,7,2,3] [] Required := by
  refine collision 1 3 3 6 25 ?_
  decide +kernel

theorem step435603 : Forces 13 101 16 [1,10,0,8,13,4,14,6,15,7,2,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step411658 : Forces 13 101 15 [1,10,0,8,13,4,14,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step435601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411659 : Forces 13 101 15 [1,10,0,8,13,4,0,6,14,7,2,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step364074 : Forces 13 101 14 [1,10,0,8,13,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step411656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411658⟩, True.intro⟩, step411659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411660 : Forces 13 101 15 [1,10,0,8,0,4,13,6,0,7,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step435604 : Forces 13 101 16 [1,10,14,8,0,4,13,6,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step435605 : Forces 13 101 16 [1,10,14,8,15,4,13,6,0,7,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step435606 : Forces 13 101 16 [1,10,14,8,0,4,13,6,15,7,2,3] [] Required := by
  refine collision 1 3 8 11 24 ?_
  decide +kernel

theorem step411661 : Forces 13 101 15 [1,10,14,8,0,4,13,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step435604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435607 : Forces 13 101 16 [1,10,0,8,14,4,13,6,0,7,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435608 : Forces 13 101 16 [1,10,15,8,14,4,13,6,0,7,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step435609 : Forces 13 101 16 [1,10,0,8,14,4,13,6,15,7,2,3] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step411662 : Forces 13 101 15 [1,10,0,8,14,4,13,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step435607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411663 : Forces 13 101 15 [1,10,0,8,0,4,13,6,14,7,2,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step364075 : Forces 13 101 14 [1,10,0,8,0,4,13,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step411660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411661⟩, True.intro⟩, step411662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step364076 : Forces 13 101 14 [1,10,0,8,0,4,0,6,13,7,2,3] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step280509 : Forces 13 101 13 [1,10,0,8,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step364072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step364073⟩, True.intro⟩, step364074⟩, True.intro⟩, step364075⟩, True.intro⟩, step364076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192322 : Forces 13 101 12 [1,10,0,8,0,4,0,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step280509
  decide +kernel

theorem step120719 : Forces 13 101 11 [1,10,0,8,0,4,0,6,0,7,2,3] [] Required := by
  refine advance 0 2 ?_ step192322
  decide +kernel

theorem step192323 : Forces 13 101 12 [1,0,10,8,0,4,0,6,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step192324 : Forces 13 101 12 [1,11,10,8,0,4,0,6,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step192325 : Forces 13 101 12 [1,0,10,8,11,4,0,6,0,7,2,3] [] Required := by
  refine priced 7 [(1,p 0x325a5044839841ca1ce4122082)] ?_
  decide +kernel

theorem step364077 : Forces 13 101 14 [1,0,10,8,0,4,11,6,0,7,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step445686 : Forces 13 101 17 [1,13,10,8,0,4,11,6,0,7,2,3] [16] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step445687 : Forces 13 101 17 [1,13,10,8,16,4,11,6,0,7,2,3] [] Required := by
  refine collision 1 4 4 7 31 ?_
  decide +kernel

theorem step445688 : Forces 13 101 17 [1,13,10,8,0,4,11,6,16,7,2,3] [] Required := by
  refine collision 1 3 8 10 23 ?_
  decide +kernel

theorem step435610 : Forces 13 101 16 [1,13,10,8,0,4,11,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step445686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411664 : Forces 13 101 15 [1,13,10,8,0,4,11,6,0,7,2,3] [] Required := by
  refine advance 5 7 ?_ step435610
  decide +kernel

theorem step364078 : Forces 13 101 14 [1,13,10,8,0,4,11,6,0,7,2,3] [] Required := by
  refine advance 0 2 ?_ step411664
  decide +kernel

theorem step364079 : Forces 13 101 14 [1,0,10,8,13,4,11,6,0,7,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step364080 : Forces 13 101 14 [1,0,10,8,0,4,11,6,13,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step280510 : Forces 13 101 13 [1,0,10,8,0,4,11,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step364077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step364078⟩, True.intro⟩, True.intro⟩, step364079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step192326 : Forces 13 101 12 [1,0,10,8,0,4,11,6,0,7,2,3] [] Required := by
  refine advance 9 12 ?_ step280510
  decide +kernel

theorem step192327 : Forces 13 101 12 [1,0,10,8,0,4,0,6,11,7,2,3] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step120720 : Forces 13 101 11 [1,0,10,8,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step192323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step192324⟩, True.intro⟩, True.intro⟩, step192325⟩, True.intro⟩, step192326⟩, True.intro⟩, step192327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120721 : Forces 13 101 11 [1,0,0,8,10,4,0,6,0,7,2,3] [] Required := by
  refine priced 9998 [(294,p 0xc98941320e61072883906962882),(588,p 0xc98941320e61072873906922082),(294,p 0x4a5244739848a1082),(1765,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step120722 : Forces 13 101 11 [1,0,0,8,0,4,10,6,0,7,2,3] [] Required := by
  refine priced 10 [(1,p 0xc98940949c4a4c4472906922082),(1,p 0x529438a1082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step120723 : Forces 13 101 11 [1,0,0,8,0,4,0,6,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step65752 : Forces 13 101 10 [1,0,0,8,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step120718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step120719⟩, step120720⟩, True.intro⟩, step120721⟩, True.intro⟩, step120722⟩, True.intro⟩, step120723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31058 : Forces 13 101 9 [1,0,0,8,0,4,0,6,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step65752
  decide +kernel

theorem step31059 : Forces 13 101 9 [1,0,0,0,8,4,0,6,0,7,2,3] [] Required := by
  refine collision 4 6 9 12 12 ?_
  decide +kernel

theorem step31060 : Forces 13 101 9 [1,0,0,0,0,4,8,6,0,7,2,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step31061 : Forces 13 101 9 [1,0,0,0,0,4,0,6,8,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c939889e5962882),(1,p 0x4c839879a4922082),(1,p 0x44739869638e1882)] ?_
  decide +kernel

theorem step14143 : Forces 13 101 8 [1,0,0,0,0,4,0,6,0,7,2,3] [] Required := by
  refine splitGap ?_ step31055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31056⟩, step31057⟩, step31058⟩, step31059⟩, True.intro⟩, step31060⟩, True.intro⟩, step31061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14144 : Forces 13 101 8 [1,0,0,0,0,4,0,0,6,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step65753 : Forces 13 101 10 [1,7,0,0,0,4,0,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
