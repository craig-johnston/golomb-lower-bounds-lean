import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20785 : Forces 13 101 8 [4,1,0,0,0,0,6,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step20786 : Forces 13 101 8 [4,1,7,0,0,0,6,3,0,0,0,2] [] Required := by
  refine priced 10000 [(156,p 0xcb2c96940a49c9a268a41852082902),(469,p 0xcb2b94940949c8a258a41852082902),(156,p 0xcb2b94940949c89a58a41852082902),(157,p 0xcb2b94940949c89a58a41852082102),(468,p 0xcb2a94940949c89a58841842082102),(156,p 0x195494a47962108),(1251,p 0x65525291e294a),(156,p 0x64a528294a)] ?_
  decide +kernel

theorem step20787 : Forces 13 101 8 [4,1,0,7,0,0,6,3,0,0,0,2] [] Required := by
  refine priced 10001 [(222,p 0xcb2c98940c49c9a241482c518828c2),(445,p 0xcb2c96940a49c9a241482c518828c2),(666,p 0xcb2a92940949c89e294824418820c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step47645 : Forces 13 101 9 [4,1,0,0,7,0,6,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step47646 : Forces 13 101 9 [4,1,8,0,7,0,6,3,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 9 ?_
  decide +kernel

theorem step47647 : Forces 13 101 9 [4,1,0,8,7,0,6,3,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step47648 : Forces 13 101 9 [4,1,0,0,7,8,6,3,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step47649 : Forces 13 101 9 [4,1,0,0,7,0,6,3,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47650 : Forces 13 101 9 [4,1,0,0,7,0,6,3,0,8,0,2] [] Required := by
  refine priced 10002 [(392,p 0x64c5a8c98940a49c99062912c518828c2),(196,p 0x64c5a8c96940a49c890628d2c518828c2),(785,p 0x64c5a8a94940949c890628b24418820c2),(2352,p 0x5ad6)] ?_
  decide +kernel

theorem step250468 : Forces 13 101 12 [4,1,0,0,7,0,6,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250469 : Forces 13 101 12 [4,1,11,0,7,0,6,3,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step250470 : Forces 13 101 12 [4,1,0,11,7,0,6,3,0,0,8,2] [] Required := by
  refine priced 10001 [(270,p 0x1964c4a0524e4c8314418834618828c2),(541,p 0x1964c4a0524e4c831439882c518828c2),(270,p 0x195494a04a4e44831431882c518820c2)] ?_
  decide +kernel

theorem step250471 : Forces 13 101 12 [4,1,0,0,7,11,6,3,0,0,8,2] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a0624e292612929134618828c2),(362,p 0x1964c4a0524e252612929134618828c2),(120,p 0x1964c4a0524e25261292912c518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250472 : Forces 13 101 12 [4,1,0,0,7,0,6,3,11,0,8,2] [] Required := by
  refine priced 9998 [(612,p 0x19314918a40c51c99262912c518828c2),(204,p 0x19314918a40c51c990628f2c518828c2),(204,p 0x294a0e63091c318818c2),(1021,p 0x631848e18c4)] ?_
  decide +kernel

theorem step347355 : Forces 13 101 13 [4,1,0,0,7,0,6,3,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step431660 : Forces 13 101 15 [4,1,12,0,7,0,6,3,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step431661 : Forces 13 101 15 [4,1,12,14,7,0,6,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step431662 : Forces 13 101 15 [4,1,12,0,7,14,6,3,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step431663 : Forces 13 101 15 [4,1,12,0,7,0,6,3,14,11,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step403002 : Forces 13 101 14 [4,1,12,0,7,0,6,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step431660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431661⟩, True.intro⟩, step431662⟩, True.intro⟩, True.intro⟩, step431663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347356 : Forces 13 101 13 [4,1,12,0,7,0,6,3,0,11,8,2] [] Required := by
  refine advance 1 3 ?_ step403002
  decide +kernel

theorem step347357 : Forces 13 101 13 [4,1,0,12,7,0,6,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step347358 : Forces 13 101 13 [4,1,0,0,7,12,6,3,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step347359 : Forces 13 101 13 [4,1,0,0,7,0,6,3,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step250473 : Forces 13 101 12 [4,1,0,0,7,0,6,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step347355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347356⟩, step347357⟩, True.intro⟩, step347358⟩, True.intro⟩, True.intro⟩, step347359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163519 : Forces 13 101 11 [4,1,0,0,7,0,6,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step250468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250469⟩, step250470⟩, True.intro⟩, step250471⟩, True.intro⟩, True.intro⟩, step250472⟩, step250473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97600 : Forces 13 101 10 [4,1,0,0,7,0,6,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step163519
  decide +kernel

theorem step47651 : Forces 13 101 9 [4,1,0,0,7,0,6,3,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step97600
  decide +kernel

theorem step20788 : Forces 13 101 8 [4,1,0,0,7,0,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step47645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47646⟩, step47647⟩, True.intro⟩, step47648⟩, True.intro⟩, True.intro⟩, step47649⟩, step47650⟩, step47651⟩, True.intro⟩
  decide +kernel

theorem step20789 : Forces 13 101 8 [4,1,0,0,0,7,6,3,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20790 : Forces 13 101 8 [4,1,0,0,0,0,6,3,7,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb26292314816a3934d12c518828c2),(277,p 0xcb26292314816a39344d2c518828c2),(834,p 0xc94a50f2c91c318818c2),(555,p 0xb5ac2108)] ?_
  decide +kernel

theorem step47652 : Forces 13 101 9 [4,1,0,0,0,0,6,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47653 : Forces 13 101 9 [4,1,8,0,0,0,6,3,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 9 ?_
  decide +kernel

theorem step47654 : Forces 13 101 9 [4,1,0,8,0,0,6,3,0,7,0,2] [] Required := by
  refine priced 10001 [(185,p 0x64c5a8c98940c49caa241482c518828c2),(556,p 0x64c5a8c94940a49c9a241482c518828c2),(185,p 0x64c5a8a94940949c89e294824418820c2),(185,p 0x64c5a8a94940949c89a294824418820c2),(185,p 0x3262d45494a089a294824418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step47655 : Forces 13 101 9 [4,1,0,0,8,0,6,3,0,7,0,2] [] Required := by
  refine priced 10002 [(392,p 0x64c5a8c98940a49c99062912c518828c2),(196,p 0x64c5a8c96940a49c890628d2c518828c2),(785,p 0x64c5a8a94940949c890628b24418820c2),(2352,p 0x5ad6)] ?_
  decide +kernel

theorem step47656 : Forces 13 101 9 [4,1,0,0,0,8,6,3,0,7,0,2] [] Required := by
  refine priced 10004 [(537,p 0x64c5a8c98940c49c524c45134618828c2),(48,p 0x3262d454a4a04a4e34b24418820c2),(293,p 0x19316a2a4a5034b24418820c2),(634,p 0x19316a264a5034b1c318818c2),(49,p 0x19316a264a503491c318818c2)] ?_
  decide +kernel

theorem step47657 : Forces 13 101 9 [4,1,0,0,0,0,6,3,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step47658 : Forces 13 101 9 [4,1,0,0,0,0,6,3,0,7,8,2] [] Required := by
  refine priced 16 [(1,p 0x1931281893954512c518828c2),(1,p 0x99294112c91c318818c2),(2,p 0x69648e18c4),(2,p 0x162108)] ?_
  decide +kernel

theorem step20791 : Forces 13 101 8 [4,1,0,0,0,0,6,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step47652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47653⟩, step47654⟩, step47655⟩, step47656⟩, True.intro⟩, True.intro⟩, step47657⟩, True.intro⟩, step47658⟩, True.intro⟩
  decide +kernel

theorem step20792 : Forces 13 101 8 [4,1,0,0,0,0,6,3,0,0,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step9262 : Forces 13 101 7 [4,1,0,0,0,0,6,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step20785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20786⟩, step20787⟩, step20788⟩, step20789⟩, True.intro⟩, True.intro⟩, step20790⟩, step20791⟩, step20792⟩, True.intro⟩
  decide +kernel

theorem step9263 : Forces 13 101 7 [4,1,0,0,0,0,0,3,6,0,0,2] [] Required := by
  refine priced 10001 [(119,p 0x1964c52462906554d334618830c2),(60,p 0x1964c52462905534cf34618830c2),(758,p 0x1964c524629055344d2c518828c2),(90,p 0xcae52924d134b24418820c2),(163,p 0x62d63cd2c91c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step20793 : Forces 13 101 8 [4,1,0,0,0,0,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20794 : Forces 13 101 8 [4,1,7,0,0,0,0,3,0,6,0,2] [] Required := by
  refine priced 80 [(1,p 0xc98b51931282a9a268c41862082902),(1,p 0xc98b51931282a8a268a41852082902),(11,p 0xc98b51529282289a58841842082102),(5,p 0xc98b51525282269a2108),(9,p 0x79a294a),(8,p 0x294a)] ?_
  decide +kernel

theorem step47659 : Forces 13 101 9 [4,1,0,7,0,0,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47660 : Forces 13 101 9 [4,1,8,7,0,0,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step47661 : Forces 13 101 9 [4,1,0,7,8,0,0,3,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step47662 : Forces 13 101 9 [4,1,0,7,0,8,0,3,0,6,0,2] [] Required := by
  refine priced 34 [(1,p 0x64c5a8c98941928e622414834618828c2),(1,p 0x64c5a8c98941528e622414834618828c2),(2,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step47663 : Forces 13 101 9 [4,1,0,7,0,0,8,3,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c98940a49c9a241482c518828c2),(333,p 0x64c5a8a94940949c89a314824418820c2),(333,p 0x3262d45494a089a314824418820c2)] ?_
  decide +kernel

theorem step47664 : Forces 13 101 9 [4,1,0,7,0,0,0,3,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step97601 : Forces 13 101 10 [4,1,0,7,0,0,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step97602 : Forces 13 101 10 [4,1,9,7,0,0,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97603 : Forces 13 101 10 [4,1,0,7,9,0,0,3,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step250474 : Forces 13 101 12 [4,1,0,7,0,9,0,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250475 : Forces 13 101 12 [4,1,11,7,0,9,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step250476 : Forces 13 101 12 [4,1,0,7,11,9,0,3,0,6,8,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step250477 : Forces 13 101 12 [4,1,0,7,0,9,11,3,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step250478 : Forces 13 101 12 [4,1,0,7,0,9,0,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step163520 : Forces 13 101 11 [4,1,0,7,0,9,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step250474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250475⟩, True.intro⟩, step250476⟩, True.intro⟩, step250477⟩, True.intro⟩, step250478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97604 : Forces 13 101 10 [4,1,0,7,0,9,0,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163520
  decide +kernel

theorem step250479 : Forces 13 101 12 [4,1,0,7,0,0,9,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250480 : Forces 13 101 12 [4,1,11,7,0,0,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step250481 : Forces 13 101 12 [4,1,0,7,11,0,9,3,0,6,8,2] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e44831441882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step403003 : Forces 13 101 14 [4,1,0,7,0,11,9,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403004 : Forces 13 101 14 [4,1,13,7,0,11,9,3,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step403005 : Forces 13 101 14 [4,1,0,7,13,11,9,3,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step403006 : Forces 13 101 14 [4,1,0,7,0,11,9,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step347360 : Forces 13 101 13 [4,1,0,7,0,11,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step403003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403004⟩, True.intro⟩, step403005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250482 : Forces 13 101 12 [4,1,0,7,0,11,9,3,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step347360
  decide +kernel

theorem step250483 : Forces 13 101 12 [4,1,0,7,0,0,9,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step163521 : Forces 13 101 11 [4,1,0,7,0,0,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step250479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250480⟩, True.intro⟩, step250481⟩, step250482⟩, True.intro⟩, True.intro⟩, step250483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97605 : Forces 13 101 10 [4,1,0,7,0,0,9,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163521
  decide +kernel

theorem step97606 : Forces 13 101 10 [4,1,0,7,0,0,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step47665 : Forces 13 101 9 [4,1,0,7,0,0,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step97601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97602⟩, True.intro⟩, step97603⟩, step97604⟩, step97605⟩, True.intro⟩, step97606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20795 : Forces 13 101 8 [4,1,0,7,0,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step47659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47660⟩, True.intro⟩, step47661⟩, step47662⟩, step47663⟩, True.intro⟩, step47664⟩, True.intro⟩, step47665⟩, True.intro⟩
  decide +kernel

theorem step47666 : Forces 13 101 9 [4,1,0,0,7,0,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47667 : Forces 13 101 9 [4,1,8,0,7,0,0,3,0,6,0,2] [] Required := by
  refine priced 4 [(1,p 0x3262d454a4a08a2318a2c420c2104)] ?_
  decide +kernel

theorem step47668 : Forces 13 101 9 [4,1,0,8,7,0,0,3,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step97607 : Forces 13 101 10 [4,1,0,0,7,8,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97608 : Forces 13 101 10 [4,1,9,0,7,8,0,3,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839468c41862082902),(1,p 0x19316a2a525044839839ca2c420c2104),(1,p 0x19316a12948839c2108)] ?_
  decide +kernel

theorem step97609 : Forces 13 101 10 [4,1,0,9,7,8,0,3,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97610 : Forces 13 101 10 [4,1,0,0,7,8,9,3,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97611 : Forces 13 101 10 [4,1,0,0,7,8,0,3,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step97612 : Forces 13 101 10 [4,1,0,0,7,8,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step47669 : Forces 13 101 9 [4,1,0,0,7,8,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step97607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97608⟩, step97609⟩, True.intro⟩, True.intro⟩, step97610⟩, True.intro⟩, step97611⟩, True.intro⟩, step97612⟩, True.intro⟩
  decide +kernel

theorem step97613 : Forces 13 101 10 [4,1,0,0,7,0,8,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97614 : Forces 13 101 10 [4,1,9,0,7,0,8,3,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step97615 : Forces 13 101 10 [4,1,0,9,7,0,8,3,0,6,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97616 : Forces 13 101 10 [4,1,0,0,7,9,8,3,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97617 : Forces 13 101 10 [4,1,0,0,7,0,8,3,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step97618 : Forces 13 101 10 [4,1,0,0,7,0,8,3,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step47670 : Forces 13 101 9 [4,1,0,0,7,0,8,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step97613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97614⟩, step97615⟩, True.intro⟩, step97616⟩, True.intro⟩, True.intro⟩, step97617⟩, True.intro⟩, step97618⟩, True.intro⟩
  decide +kernel

theorem step47671 : Forces 13 101 9 [4,1,0,0,7,0,0,3,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97619 : Forces 13 101 10 [4,1,0,0,7,0,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97620 : Forces 13 101 10 [4,1,9,0,7,0,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97621 : Forces 13 101 10 [4,1,0,9,7,0,0,3,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step97622 : Forces 13 101 10 [4,1,0,0,7,9,0,3,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step250484 : Forces 13 101 12 [4,1,0,0,7,0,9,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250485 : Forces 13 101 12 [4,1,11,0,7,0,9,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step250486 : Forces 13 101 12 [4,1,0,11,7,0,9,3,0,6,8,2] [] Required := by
  refine priced 20 [(2,p 0x64c4a0524e44831441882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step250487 : Forces 13 101 12 [4,1,0,0,7,11,9,3,0,6,8,2] [] Required := by
  refine priced 10003 [(667,p 0x32625029271293112c518828c2),(1333,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step250488 : Forces 13 101 12 [4,1,0,0,7,0,9,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step163522 : Forces 13 101 11 [4,1,0,0,7,0,9,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step250484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250485⟩, step250486⟩, True.intro⟩, step250487⟩, True.intro⟩, True.intro⟩, step250488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97623 : Forces 13 101 10 [4,1,0,0,7,0,9,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163522
  decide +kernel

theorem step97624 : Forces 13 101 10 [4,1,0,0,7,0,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step47672 : Forces 13 101 9 [4,1,0,0,7,0,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step97619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97620⟩, step97621⟩, True.intro⟩, step97622⟩, step97623⟩, True.intro⟩, step97624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20796 : Forces 13 101 8 [4,1,0,0,7,0,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step47666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47667⟩, step47668⟩, True.intro⟩, step47669⟩, step47670⟩, True.intro⟩, step47671⟩, True.intro⟩, step47672⟩, True.intro⟩
  decide +kernel

theorem step47673 : Forces 13 101 9 [4,1,0,0,0,7,0,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47674 : Forces 13 101 9 [4,1,8,0,0,7,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step97625 : Forces 13 101 10 [4,1,0,8,0,7,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97626 : Forces 13 101 10 [4,1,9,8,0,7,0,3,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97627 : Forces 13 101 10 [4,1,0,8,9,7,0,3,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97628 : Forces 13 101 10 [4,1,0,8,0,7,9,3,0,6,0,2] [] Required := by
  refine priced 9998 [(526,p 0x3262d464c4a05a4e292622414834618828c2),(351,p 0x19316a2e525025271e314824418820c2),(351,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step97629 : Forces 13 101 10 [4,1,0,8,0,7,0,3,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163523 : Forces 13 101 11 [4,1,0,8,0,7,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163524 : Forces 13 101 11 [4,1,10,8,0,7,0,3,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163525 : Forces 13 101 11 [4,1,0,8,10,7,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step163526 : Forces 13 101 11 [4,1,0,8,0,7,10,3,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step163527 : Forces 13 101 11 [4,1,0,8,0,7,0,3,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97630 : Forces 13 101 10 [4,1,0,8,0,7,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step163523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163524⟩, True.intro⟩, step163525⟩, True.intro⟩, step163526⟩, True.intro⟩, step163527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47675 : Forces 13 101 9 [4,1,0,8,0,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step97625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97626⟩, True.intro⟩, step97627⟩, True.intro⟩, step97628⟩, True.intro⟩, step97629⟩, True.intro⟩, step97630⟩, True.intro⟩
  decide +kernel

theorem step97631 : Forces 13 101 10 [4,1,0,0,8,7,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97632 : Forces 13 101 10 [4,1,9,0,8,7,0,3,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839468c41862082902),(1,p 0x19316a2a525044839839ca2c420c2104),(1,p 0x19316a12948839c2108)] ?_
  decide +kernel

theorem step97633 : Forces 13 101 10 [4,1,0,9,8,7,0,3,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97634 : Forces 13 101 10 [4,1,0,0,8,7,9,3,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97635 : Forces 13 101 10 [4,1,0,0,8,7,0,3,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step97636 : Forces 13 101 10 [4,1,0,0,8,7,0,3,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step47676 : Forces 13 101 9 [4,1,0,0,8,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step97631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97632⟩, step97633⟩, True.intro⟩, True.intro⟩, step97634⟩, True.intro⟩, step97635⟩, True.intro⟩, step97636⟩, True.intro⟩
  decide +kernel

theorem step47677 : Forces 13 101 9 [4,1,0,0,0,7,8,3,0,6,0,2] [] Required := by
  refine priced 10004 [(537,p 0x64c5a8c98940c49c524c45134618828c2),(48,p 0x3262d454a4a04a4e34b24418820c2),(293,p 0x19316a2a4a5034b24418820c2),(634,p 0x19316a264a5034b1c318818c2),(49,p 0x19316a264a503491c318818c2)] ?_
  decide +kernel

theorem step47678 : Forces 13 101 9 [4,1,0,0,0,7,0,3,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97637 : Forces 13 101 10 [4,1,0,0,0,7,0,3,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97638 : Forces 13 101 10 [4,1,9,0,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step250489 : Forces 13 101 12 [4,1,0,9,0,7,0,3,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250490 : Forces 13 101 12 [4,1,11,9,0,7,0,3,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step347361 : Forces 13 101 13 [4,1,0,9,11,7,0,3,0,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347362 : Forces 13 101 13 [4,1,12,9,11,7,0,3,0,6,8,2] [] Required := by
  refine priced 40 [(1,p 0x64c4a0992730839439c8),(2,p 0x3262504c939841ca),(5,p 0x1325282239cc)] ?_
  decide +kernel

theorem step403007 : Forces 13 101 14 [4,1,0,9,11,7,12,3,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403008 : Forces 13 101 14 [4,1,13,9,11,7,12,3,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step403009 : Forces 13 101 14 [4,1,0,9,11,7,12,3,13,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step347363 : Forces 13 101 13 [4,1,0,9,11,7,12,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step403007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347364 : Forces 13 101 13 [4,1,0,9,11,7,0,3,12,6,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step250491 : Forces 13 101 12 [4,1,0,9,11,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step347361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347363⟩, True.intro⟩, step347364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250492 : Forces 13 101 12 [4,1,0,9,0,7,11,3,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step250493 : Forces 13 101 12 [4,1,0,9,0,7,0,3,11,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step163528 : Forces 13 101 11 [4,1,0,9,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step250489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250490⟩, True.intro⟩, step250491⟩, True.intro⟩, step250492⟩, True.intro⟩, step250493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97639 : Forces 13 101 10 [4,1,0,9,0,7,0,3,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163528
  decide +kernel

theorem step97640 : Forces 13 101 10 [4,1,0,0,9,7,0,3,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step97641 : Forces 13 101 10 [4,1,0,0,0,7,9,3,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step97642 : Forces 13 101 10 [4,1,0,0,0,7,0,3,9,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47679 : Forces 13 101 9 [4,1,0,0,0,7,0,3,0,6,8,2] [] Required := by
  refine splitGap ?_ step97637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97638⟩, step97639⟩, step97640⟩, True.intro⟩, step97641⟩, True.intro⟩, step97642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20797 : Forces 13 101 8 [4,1,0,0,0,7,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step47673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47674⟩, step47675⟩, step47676⟩, True.intro⟩, step47677⟩, True.intro⟩, step47678⟩, True.intro⟩, step47679⟩, True.intro⟩
  decide +kernel

theorem step47680 : Forces 13 101 9 [4,1,0,0,0,0,7,3,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47681 : Forces 13 101 9 [4,1,8,0,0,0,7,3,0,6,0,2] [] Required := by
  refine priced 16 [(3,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc98b5094a46962108)] ?_
  decide +kernel

theorem step47682 : Forces 13 101 9 [4,1,0,8,0,0,7,3,0,6,0,2] [] Required := by
  refine priced 10001 [(714,p 0x64c5a8c98940a49c9a241482c518828c2),(715,p 0x3262d45494a089a294824418818c2)] ?_
  decide +kernel

theorem step97643 : Forces 13 101 10 [4,1,0,0,8,0,7,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97644 : Forces 13 101 10 [4,1,9,0,8,0,7,3,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step97645 : Forces 13 101 10 [4,1,0,9,8,0,7,3,0,6,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97646 : Forces 13 101 10 [4,1,0,0,8,9,7,3,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97647 : Forces 13 101 10 [4,1,0,0,8,0,7,3,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step347365 : Forces 13 101 13 [4,1,0,0,8,0,7,3,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347366 : Forces 13 101 13 [4,1,12,0,8,0,7,3,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347367 : Forces 13 101 13 [4,1,0,12,8,0,7,3,0,6,9,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0524e4c831441882c518828c2),(1,p 0x18c60e18c4)] ?_
  decide +kernel

theorem step347368 : Forces 13 101 13 [4,1,0,0,8,12,7,3,0,6,9,2] [] Required := by
  refine priced 9999 [(370,p 0x64c4a0624e29261292912c518828c2),(2223,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347369 : Forces 13 101 13 [4,1,0,0,8,0,7,3,12,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250494 : Forces 13 101 12 [4,1,0,0,8,0,7,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step347365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347366⟩, step347367⟩, True.intro⟩, step347368⟩, True.intro⟩, True.intro⟩, step347369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163529 : Forces 13 101 11 [4,1,0,0,8,0,7,3,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step250494
  decide +kernel

theorem step97648 : Forces 13 101 10 [4,1,0,0,8,0,7,3,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step163529
  decide +kernel

theorem step47683 : Forces 13 101 9 [4,1,0,0,8,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step97643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97644⟩, step97645⟩, True.intro⟩, step97646⟩, True.intro⟩, True.intro⟩, step97647⟩, True.intro⟩, step97648⟩, True.intro⟩
  decide +kernel

theorem step47684 : Forces 13 101 9 [4,1,0,0,0,8,7,3,0,6,0,2] [] Required := by
  refine priced 10004 [(537,p 0x64c5a8c98940c49c524c45134618828c2),(48,p 0x3262d454a4a04a4e34b24418820c2),(293,p 0x19316a2a4a5034b24418820c2),(634,p 0x19316a264a5034b1c318818c2),(49,p 0x19316a264a503491c318818c2)] ?_
  decide +kernel

theorem step47685 : Forces 13 101 9 [4,1,0,0,0,0,7,3,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step47686 : Forces 13 101 9 [4,1,0,0,0,0,7,3,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step20798 : Forces 13 101 8 [4,1,0,0,0,0,7,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step47680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47681⟩, step47682⟩, step47683⟩, step47684⟩, True.intro⟩, True.intro⟩, step47685⟩, True.intro⟩, step47686⟩, True.intro⟩
  decide +kernel

theorem step20799 : Forces 13 101 8 [4,1,0,0,0,0,0,3,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04d344f2c518828c2),(1,p 0x64c5a862d24d13cd24418820c2),(1,p 0x3262d444f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
