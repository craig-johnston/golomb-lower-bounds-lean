import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30435 : Forces 13 101 9 [1,0,4,0,0,7,0,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step118748 : Forces 13 101 11 [1,8,4,0,0,7,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step118749 : Forces 13 101 11 [1,8,4,10,0,7,0,6,0,0,2,3] [] Required := by
  refine priced 9999 [(476,p 0x1964c4a099273111ca40c51862883142),(1905,p 0xca64a50447398314a)] ?_
  decide +kernel

theorem step188861 : Forces 13 101 12 [1,8,4,0,10,7,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188862 : Forces 13 101 12 [1,8,4,11,10,7,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step188863 : Forces 13 101 12 [1,8,4,0,10,7,11,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step188864 : Forces 13 101 12 [1,8,4,0,10,7,0,6,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step188865 : Forces 13 101 12 [1,8,4,0,10,7,0,6,0,11,2,3] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step118750 : Forces 13 101 11 [1,8,4,0,10,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step188861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188862⟩, True.intro⟩, True.intro⟩, step188863⟩, True.intro⟩, step188864⟩, step188865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118751 : Forces 13 101 11 [1,8,4,0,0,7,10,6,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a06922106),(1667,p 0x94a46922106)] ?_
  decide +kernel

theorem step188866 : Forces 13 101 12 [1,8,4,0,0,7,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step188867 : Forces 13 101 12 [1,8,4,11,0,7,0,6,10,0,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step410332 : Forces 13 101 15 [1,8,4,0,11,7,0,6,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step410333 : Forces 13 101 15 [1,8,4,14,11,7,0,6,10,0,2,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step434946 : Forces 13 101 16 [1,8,4,0,11,7,14,6,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step434947 : Forces 13 101 16 [1,8,4,15,11,7,14,6,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step434948 : Forces 13 101 16 [1,8,4,0,11,7,14,6,10,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410334 : Forces 13 101 15 [1,8,4,0,11,7,14,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step434946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step434947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410335 : Forces 13 101 15 [1,8,4,0,11,7,0,6,10,14,2,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step361605 : Forces 13 101 14 [1,8,4,0,11,7,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step410332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410333⟩, True.intro⟩, True.intro⟩, step410334⟩, True.intro⟩, True.intro⟩, step410335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276368 : Forces 13 101 13 [1,8,4,0,11,7,0,6,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step361605
  decide +kernel

theorem step188868 : Forces 13 101 12 [1,8,4,0,11,7,0,6,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step276368
  decide +kernel

theorem step188869 : Forces 13 101 12 [1,8,4,0,0,7,11,6,10,0,2,3] [] Required := by
  refine priced 2 [(1,p 0xb5285922106),(1,p 0x294a)] ?_
  decide +kernel

theorem step188870 : Forces 13 101 12 [1,8,4,0,0,7,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step118752 : Forces 13 101 11 [1,8,4,0,0,7,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step188866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188867⟩, step188868⟩, True.intro⟩, step188869⟩, True.intro⟩, True.intro⟩, step188870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118753 : Forces 13 101 11 [1,8,4,0,0,7,0,6,0,10,2,3] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step64459 : Forces 13 101 10 [1,8,4,0,0,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118749⟩, step118750⟩, True.intro⟩, step118751⟩, True.intro⟩, step118752⟩, step118753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30436 : Forces 13 101 9 [1,8,4,0,0,7,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64459
  decide +kernel

theorem step64460 : Forces 13 101 10 [1,0,4,8,0,7,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step64461 : Forces 13 101 10 [1,9,4,8,0,7,0,6,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x1964c4a0992730f18a40c51852882942),(666,p 0x32992941320e61a2948),(667,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step64462 : Forces 13 101 10 [1,0,4,8,9,7,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step118754 : Forces 13 101 11 [1,0,4,8,0,7,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118755 : Forces 13 101 11 [1,10,4,8,0,7,9,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118756 : Forces 13 101 11 [1,0,4,8,10,7,9,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step118757 : Forces 13 101 11 [1,0,4,8,0,7,9,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118758 : Forces 13 101 11 [1,0,4,8,0,7,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64463 : Forces 13 101 10 [1,0,4,8,0,7,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118755⟩, True.intro⟩, True.intro⟩, step118756⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118757⟩, step118758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64464 : Forces 13 101 10 [1,0,4,8,0,7,0,6,9,0,2,3] [] Required := by
  refine priced 10002 [(172,p 0x19314918a41324e622394818a3162882),(173,p 0x19314918a41324e622314818a3162882),(517,p 0x19314916a41324e61e314818a3122082),(690,p 0xc94a49320e61a294814a3122082)] ?_
  decide +kernel

theorem step64465 : Forces 13 101 10 [1,0,4,8,0,7,0,6,0,9,2,3] [] Required := by
  refine priced 10001 [(1154,p 0xc96941320e61e314818a3122082),(577,p 0x94a4890730d14a40e1882),(192,p 0x25292239cc14a50e1882)] ?_
  decide +kernel

theorem step30437 : Forces 13 101 9 [1,0,4,8,0,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64461⟩, True.intro⟩, True.intro⟩, step64462⟩, True.intro⟩, step64463⟩, True.intro⟩, step64464⟩, step64465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64466 : Forces 13 101 10 [1,0,4,0,8,7,0,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step188871 : Forces 13 101 12 [1,9,4,0,8,7,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step188872 : Forces 13 101 12 [1,9,4,11,8,7,0,6,0,0,2,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step276369 : Forces 13 101 13 [1,9,4,0,8,7,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step276370 : Forces 13 101 13 [1,9,4,12,8,7,11,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 24 ?_
  decide +kernel

theorem step276371 : Forces 13 101 13 [1,9,4,0,8,7,11,6,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step276372 : Forces 13 101 13 [1,9,4,0,8,7,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step188873 : Forces 13 101 12 [1,9,4,0,8,7,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step276369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276371⟩, step276372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276373 : Forces 13 101 13 [1,9,4,0,8,7,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276374 : Forces 13 101 13 [1,9,4,12,8,7,0,6,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445506 : Forces 13 101 17 [1,9,4,0,8,7,12,6,11,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445507 : Forces 13 101 17 [1,9,4,16,8,7,12,6,11,0,2,3] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step445508 : Forces 13 101 17 [1,9,4,0,8,7,12,6,11,16,2,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step434949 : Forces 13 101 16 [1,9,4,0,8,7,12,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step445506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410336 : Forces 13 101 15 [1,9,4,0,8,7,12,6,11,0,2,3] [] Required := by
  refine advance 4 6 ?_ step434949
  decide +kernel

theorem step361606 : Forces 13 101 14 [1,9,4,0,8,7,12,6,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410336
  decide +kernel

theorem step276375 : Forces 13 101 13 [1,9,4,0,8,7,12,6,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step361606
  decide +kernel

theorem step276376 : Forces 13 101 13 [1,9,4,0,8,7,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step188874 : Forces 13 101 12 [1,9,4,0,8,7,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step276373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276374⟩, True.intro⟩, True.intro⟩, step276375⟩, True.intro⟩, True.intro⟩, step276376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step188875 : Forces 13 101 12 [1,9,4,0,8,7,0,6,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step118759 : Forces 13 101 11 [1,9,4,0,8,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step188871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step188872⟩, True.intro⟩, True.intro⟩, step188873⟩, True.intro⟩, step188874⟩, step188875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64467 : Forces 13 101 10 [1,9,4,0,8,7,0,6,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step118759
  decide +kernel

theorem step64468 : Forces 13 101 10 [1,0,4,9,8,7,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step64469 : Forces 13 101 10 [1,0,4,0,8,7,9,6,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step64470 : Forces 13 101 10 [1,0,4,0,8,7,0,6,9,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step118760 : Forces 13 101 11 [1,0,4,0,8,7,0,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step118761 : Forces 13 101 11 [1,10,4,0,8,7,0,6,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118762 : Forces 13 101 11 [1,0,4,10,8,7,0,6,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step276377 : Forces 13 101 13 [1,0,4,0,8,7,10,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276378 : Forces 13 101 13 [1,12,4,0,8,7,10,6,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step276379 : Forces 13 101 13 [1,0,4,12,8,7,10,6,0,9,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step276380 : Forces 13 101 13 [1,0,4,0,8,7,10,6,12,9,2,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step188876 : Forces 13 101 12 [1,0,4,0,8,7,10,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step276377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276378⟩, True.intro⟩, step276379⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118763 : Forces 13 101 11 [1,0,4,0,8,7,10,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step188876
  decide +kernel

theorem step118764 : Forces 13 101 11 [1,0,4,0,8,7,0,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64471 : Forces 13 101 10 [1,0,4,0,8,7,0,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step118760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118761⟩, True.intro⟩, step118762⟩, True.intro⟩, True.intro⟩, step118763⟩, True.intro⟩, step118764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30438 : Forces 13 101 9 [1,0,4,0,8,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64467⟩, True.intro⟩, step64468⟩, True.intro⟩, True.intro⟩, step64469⟩, True.intro⟩, step64470⟩, step64471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64472 : Forces 13 101 10 [1,0,4,0,0,7,8,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step64473 : Forces 13 101 10 [1,9,4,0,0,7,8,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step118765 : Forces 13 101 11 [1,0,4,9,0,7,8,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118766 : Forces 13 101 11 [1,10,4,9,0,7,8,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118767 : Forces 13 101 11 [1,0,4,9,10,7,8,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step118768 : Forces 13 101 11 [1,0,4,9,0,7,8,6,10,0,2,3] [] Required := by
  refine priced 10002 [(1000,p 0x3262922d4822314818a3122082),(667,p 0x18a50d14a4122082)] ?_
  decide +kernel

theorem step118769 : Forces 13 101 11 [1,0,4,9,0,7,8,6,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64474 : Forces 13 101 10 [1,0,4,9,0,7,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118766⟩, True.intro⟩, True.intro⟩, step118767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118768⟩, step118769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64475 : Forces 13 101 10 [1,0,4,0,9,7,8,6,0,0,2,3] [] Required := by
  refine priced 10005 [(192,p 0x1964c4a0624e312612929120831a3082),(193,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step64476 : Forces 13 101 10 [1,0,4,0,0,7,8,6,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64477 : Forces 13 101 10 [1,0,4,0,0,7,8,6,0,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30439 : Forces 13 101 9 [1,0,4,0,0,7,8,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64473⟩, True.intro⟩, step64474⟩, step64475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64476⟩, step64477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64478 : Forces 13 101 10 [1,0,4,0,0,7,0,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step64479 : Forces 13 101 10 [1,9,4,0,0,7,0,6,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step64480 : Forces 13 101 10 [1,0,4,9,0,7,0,6,8,0,2,3] [] Required := by
  refine priced 10001 [(345,p 0x19314918a41324e622314818a3162882),(862,p 0x19314916a41324e61e314818a3122082),(345,p 0x2239cc14a50e1882),(172,p 0x39ce14a50e1882)] ?_
  decide +kernel

theorem step118770 : Forces 13 101 11 [1,0,4,0,9,7,0,6,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step118771 : Forces 13 101 11 [1,10,4,0,9,7,0,6,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118772 : Forces 13 101 11 [1,0,4,10,9,7,0,6,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118773 : Forces 13 101 11 [1,0,4,0,9,7,10,6,8,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step118774 : Forces 13 101 11 [1,0,4,0,9,7,0,6,8,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step64481 : Forces 13 101 10 [1,0,4,0,9,7,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step118770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118771⟩, True.intro⟩, step118772⟩, True.intro⟩, True.intro⟩, step118773⟩, True.intro⟩, True.intro⟩, step118774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118775 : Forces 13 101 11 [1,0,4,0,0,7,9,6,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118776 : Forces 13 101 11 [1,10,4,0,0,7,9,6,8,0,2,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step118777 : Forces 13 101 11 [1,0,4,10,0,7,9,6,8,0,2,3] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step118778 : Forces 13 101 11 [1,0,4,0,10,7,9,6,8,0,2,3] [] Required := by
  refine priced 10003 [(263,p 0x326292314816a38f1883162882),(790,p 0x19314918a40d1883122082),(789,p 0x10840e1882)] ?_
  decide +kernel

theorem step118779 : Forces 13 101 11 [1,0,4,0,0,7,9,6,8,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64482 : Forces 13 101 10 [1,0,4,0,0,7,9,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step118775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118776⟩, True.intro⟩, step118777⟩, step118778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64483 : Forces 13 101 10 [1,0,4,0,0,7,0,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30440 : Forces 13 101 9 [1,0,4,0,0,7,0,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step64478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64479⟩, True.intro⟩, step64480⟩, step64481⟩, True.intro⟩, step64482⟩, True.intro⟩, True.intro⟩, step64483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30441 : Forces 13 101 9 [1,0,4,0,0,7,0,6,0,8,2,3] [] Required := by
  refine priced 10 [(1,p 0x1931282641cc44d1883122082),(1,p 0x25292239cc34910830e1882)] ?_
  decide +kernel

theorem step13977 : Forces 13 101 8 [1,0,4,0,0,7,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30436⟩, True.intro⟩, step30437⟩, step30438⟩, True.intro⟩, step30439⟩, True.intro⟩, step30440⟩, step30441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30442 : Forces 13 101 9 [1,0,4,0,0,0,7,6,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step30443 : Forces 13 101 9 [1,8,4,0,0,0,7,6,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step64484 : Forces 13 101 10 [1,0,4,8,0,0,7,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step64485 : Forces 13 101 10 [1,9,4,8,0,0,7,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step64486 : Forces 13 101 10 [1,0,4,8,9,0,7,6,0,0,2,3] [] Required := by
  refine priced 10003 [(455,p 0x1964c4a0624e44831439881cc3162882),(454,p 0x1964a4a04a4e448314398818c3162882),(455,p 0x653252812938f18c5122082)] ?_
  decide +kernel

theorem step118780 : Forces 13 101 11 [1,0,4,8,0,9,7,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step118781 : Forces 13 101 11 [1,10,4,8,0,9,7,6,0,0,2,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step118782 : Forces 13 101 11 [1,0,4,8,10,9,7,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step118783 : Forces 13 101 11 [1,0,4,8,0,9,7,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118784 : Forces 13 101 11 [1,0,4,8,0,9,7,6,0,10,2,3] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step64487 : Forces 13 101 10 [1,0,4,8,0,9,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118781⟩, True.intro⟩, True.intro⟩, step118782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118783⟩, step118784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64488 : Forces 13 101 10 [1,0,4,8,0,0,7,6,9,0,2,3] [] Required := by
  refine priced 10000 [(682,p 0x19314918a40b51c9a2394818a3162882),(227,p 0x64c52499e294814a3122082),(227,p 0x64b52489a294814a3122082),(455,p 0xf14a50e1882)] ?_
  decide +kernel

theorem step64489 : Forces 13 101 10 [1,0,4,8,0,0,7,6,0,9,2,3] [] Required := by
  refine priced 10004 [(667,p 0xc98940c49c9a239481ca3162882),(333,p 0x4c94a089a294814a3122082),(667,p 0x12948f14a50e1882)] ?_
  decide +kernel

theorem step30444 : Forces 13 101 9 [1,0,4,8,0,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64485⟩, True.intro⟩, True.intro⟩, step64486⟩, step64487⟩, True.intro⟩, True.intro⟩, step64488⟩, step64489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64490 : Forces 13 101 10 [1,0,4,0,8,0,7,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step64491 : Forces 13 101 10 [1,9,4,0,8,0,7,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step64492 : Forces 13 101 10 [1,0,4,9,8,0,7,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step118785 : Forces 13 101 11 [1,0,4,0,8,9,7,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step118786 : Forces 13 101 11 [1,10,4,0,8,9,7,6,0,0,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x6532528162106),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step118787 : Forces 13 101 11 [1,0,4,10,8,9,7,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step118788 : Forces 13 101 11 [1,0,4,0,8,9,7,6,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step118789 : Forces 13 101 11 [1,0,4,0,8,9,7,6,0,10,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c4a0624e25261292911c83162882),(1429,p 0xa92940b10830e1882),(357,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step64493 : Forces 13 101 10 [1,0,4,0,8,9,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step118785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118786⟩, True.intro⟩, step118787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118788⟩, step118789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118790 : Forces 13 101 11 [1,0,4,0,8,0,7,6,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f1483162882),(1,p 0x64c52488e628d1083122082),(1,p 0x314a1e318a14840e1882)] ?_
  decide +kernel

theorem step118791 : Forces 13 101 11 [1,10,4,0,8,0,7,6,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step118792 : Forces 13 101 11 [1,0,4,10,8,0,7,6,9,0,2,3] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step118793 : Forces 13 101 11 [1,0,4,0,8,10,7,6,9,0,2,3] [] Required := by
  refine priced 10002 [(417,p 0x326292314818a38f1c83162882),(1666,p 0x18a50b10830e1882)] ?_
  decide +kernel

theorem step118794 : Forces 13 101 11 [1,0,4,0,8,0,7,6,9,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64494 : Forces 13 101 10 [1,0,4,0,8,0,7,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step118790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118791⟩, True.intro⟩, step118792⟩, True.intro⟩, step118793⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118795 : Forces 13 101 11 [1,0,4,0,8,0,7,6,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step118796 : Forces 13 101 11 [1,10,4,0,8,0,7,6,0,9,2,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step118797 : Forces 13 101 11 [1,0,4,10,8,0,7,6,0,9,2,3] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step276381 : Forces 13 101 13 [1,0,4,0,8,10,7,6,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f1483162882),(1,p 0x19252812938d1083122082),(1,p 0x264a5014840e1882)] ?_
  decide +kernel

theorem step276382 : Forces 13 101 13 [1,12,4,0,8,10,7,6,0,9,2,3] [] Required := by
  refine collision 0 2 6 8 13 ?_
  decide +kernel

theorem step276383 : Forces 13 101 13 [1,0,4,12,8,10,7,6,0,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e2526162882),(1,p 0x324a502527122082),(1,p 0x1325280e1882)] ?_
  decide +kernel

theorem step276384 : Forces 13 101 13 [1,0,4,0,8,10,7,6,12,9,2,3] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step188877 : Forces 13 101 12 [1,0,4,0,8,10,7,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step276381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step276382⟩, True.intro⟩, step276383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118798 : Forces 13 101 11 [1,0,4,0,8,10,7,6,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step188877
  decide +kernel

theorem step118799 : Forces 13 101 11 [1,0,4,0,8,0,7,6,10,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step64495 : Forces 13 101 10 [1,0,4,0,8,0,7,6,0,9,2,3] [] Required := by
  refine splitGap ?_ step118795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118796⟩, True.intro⟩, step118797⟩, True.intro⟩, step118798⟩, True.intro⟩, True.intro⟩, step118799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30445 : Forces 13 101 9 [1,0,4,0,8,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64491⟩, True.intro⟩, step64492⟩, True.intro⟩, step64493⟩, True.intro⟩, True.intro⟩, step64494⟩, step64495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64496 : Forces 13 101 10 [1,0,4,0,0,8,7,6,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f1483162882),(1,p 0x196494a04a4e3cd1083122082),(1,p 0x32992940d14840e1882)] ?_
  decide +kernel

theorem step64497 : Forces 13 101 10 [1,9,4,0,0,8,7,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step64498 : Forces 13 101 10 [1,0,4,9,0,8,7,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64499 : Forces 13 101 10 [1,0,4,0,9,8,7,6,0,0,2,3] [] Required := by
  refine priced 10005 [(192,p 0x1964c4a0624e312612929120831a3082),(193,p 0x1964c4a0624e292612929120831a3082),(769,p 0x653252812938b10830e1882),(769,p 0x32992940910830e1882)] ?_
  decide +kernel

theorem step64500 : Forces 13 101 10 [1,0,4,0,0,8,7,6,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step64501 : Forces 13 101 10 [1,0,4,0,0,8,7,6,0,9,2,3] [] Required := by
  refine priced 10000 [(714,p 0xc98940b49c4a4c44f1c83122082),(1429,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step30446 : Forces 13 101 9 [1,0,4,0,0,8,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step64496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64497⟩, True.intro⟩, step64498⟩, step64499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64500⟩, step64501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64502 : Forces 13 101 10 [1,0,4,0,0,0,7,6,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step64503 : Forces 13 101 10 [1,9,4,0,0,0,7,6,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step64504 : Forces 13 101 10 [1,0,4,9,0,0,7,6,8,0,2,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step64505 : Forces 13 101 10 [1,0,4,0,9,0,7,6,8,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x19314918a40c51c992628f1883162882),(834,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step64506 : Forces 13 101 10 [1,0,4,0,0,9,7,6,8,0,2,3] [] Required := by
  refine priced 10002 [(312,p 0xc98a48c520628e4cf1c83162882),(626,p 0x64c5245a9044d1483122082),(625,p 0x5a9434910830e1882),(312,p 0x2c910830e1882)] ?_
  decide +kernel

theorem step64507 : Forces 13 101 10 [1,0,4,0,0,0,7,6,8,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30447 : Forces 13 101 9 [1,0,4,0,0,0,7,6,8,0,2,3] [] Required := by
  refine splitGap ?_ step64502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64503⟩, True.intro⟩, step64504⟩, step64505⟩, step64506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30448 : Forces 13 101 9 [1,0,4,0,0,0,7,6,0,8,2,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step13978 : Forces 13 101 8 [1,0,4,0,0,0,7,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step30442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30443⟩, True.intro⟩, step30444⟩, step30445⟩, step30446⟩, True.intro⟩, True.intro⟩, step30447⟩, step30448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30449 : Forces 13 101 9 [1,0,4,0,0,0,0,6,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f1483162882),(1,p 0x3262924d13cd1083122082),(1,p 0x18a5113cd14840e1882)] ?_
  decide +kernel

theorem step30450 : Forces 13 101 9 [1,8,4,0,0,0,0,6,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step30451 : Forces 13 101 9 [1,0,4,8,0,0,0,6,7,0,2,3] [] Required := by
  refine priced 10003 [(259,p 0x32629231482a9a2394818a3162882),(517,p 0x32629231482699e314818a3162882),(345,p 0x3262922d482699e314814a3122082),(431,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step64508 : Forces 13 101 10 [1,0,4,0,8,0,0,6,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f1483162882),(1,p 0x1931492688e628d1083122082),(1,p 0xc52889e318a14840e1882)] ?_
  decide +kernel

theorem step64509 : Forces 13 101 10 [1,9,4,0,8,0,0,6,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step64510 : Forces 13 101 10 [1,0,4,9,8,0,0,6,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step118800 : Forces 13 101 11 [1,0,4,0,8,9,0,6,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276385 : Forces 13 101 13 [1,10,4,0,8,9,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276386 : Forces 13 101 13 [1,10,4,12,8,9,0,6,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445509 : Forces 13 101 17 [1,10,4,0,8,9,12,6,7,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445510 : Forces 13 101 17 [1,10,4,16,8,9,12,6,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x64c5246290)] ?_
  decide +kernel

theorem step445511 : Forces 13 101 17 [1,10,4,0,8,9,12,6,7,16,2,3] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step434950 : Forces 13 101 16 [1,10,4,0,8,9,12,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step445509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410337 : Forces 13 101 15 [1,10,4,0,8,9,12,6,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434950
  decide +kernel

theorem step361607 : Forces 13 101 14 [1,10,4,0,8,9,12,6,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410337
  decide +kernel

theorem step276387 : Forces 13 101 13 [1,10,4,0,8,9,12,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step361607
  decide +kernel

theorem step276388 : Forces 13 101 13 [1,10,4,0,8,9,0,6,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188878 : Forces 13 101 12 [1,10,4,0,8,9,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step276385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276386⟩, True.intro⟩, True.intro⟩, step276387⟩, True.intro⟩, True.intro⟩, step276388⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118801 : Forces 13 101 11 [1,10,4,0,8,9,0,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188878
  decide +kernel

theorem step118802 : Forces 13 101 11 [1,0,4,10,8,9,0,6,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step118803 : Forces 13 101 11 [1,0,4,0,8,9,10,6,7,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x326292314816a38f1883162882)] ?_
  decide +kernel

theorem step118804 : Forces 13 101 11 [1,0,4,0,8,9,0,6,7,10,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step64511 : Forces 13 101 10 [1,0,4,0,8,9,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step118800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118801⟩, True.intro⟩, step118802⟩, True.intro⟩, True.intro⟩, step118803⟩, True.intro⟩, True.intro⟩, step118804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64512 : Forces 13 101 10 [1,0,4,0,8,0,9,6,7,0,2,3] [] Required := by
  refine priced 10000 [(132,p 0x19314918a40b51c992628f1883162882),(657,p 0x19314918a40b51c992628d1883162882),(132,p 0x19314918a40a51c992628d1883162882),(658,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step64513 : Forces 13 101 10 [1,0,4,0,8,0,0,6,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step30452 : Forces 13 101 9 [1,0,4,0,8,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step64508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64509⟩, True.intro⟩, step64510⟩, True.intro⟩, step64511⟩, step64512⟩, True.intro⟩, True.intro⟩, step64513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64514 : Forces 13 101 10 [1,0,4,0,0,8,0,6,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step64515 : Forces 13 101 10 [1,9,4,0,0,8,0,6,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step64516 : Forces 13 101 10 [1,0,4,9,0,8,0,6,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step118805 : Forces 13 101 11 [1,0,4,0,9,8,0,6,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step276389 : Forces 13 101 13 [1,10,4,0,9,8,0,6,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step276390 : Forces 13 101 13 [1,10,4,12,9,8,0,6,7,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c5245a904c839841ca)] ?_
  decide +kernel

theorem step445512 : Forces 13 101 17 [1,10,4,0,9,8,12,6,7,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445513 : Forces 13 101 17 [1,10,4,16,9,8,12,6,7,0,2,3] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step445514 : Forces 13 101 17 [1,10,4,0,9,8,12,6,7,16,2,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step434951 : Forces 13 101 16 [1,10,4,0,9,8,12,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step445512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410338 : Forces 13 101 15 [1,10,4,0,9,8,12,6,7,0,2,3] [] Required := by
  refine advance 0 3 ?_ step434951
  decide +kernel

theorem step361608 : Forces 13 101 14 [1,10,4,0,9,8,12,6,7,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410338
  decide +kernel

theorem step276391 : Forces 13 101 13 [1,10,4,0,9,8,12,6,7,0,2,3] [] Required := by
  refine advance 7 9 ?_ step361608
  decide +kernel

theorem step276392 : Forces 13 101 13 [1,10,4,0,9,8,0,6,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step188879 : Forces 13 101 12 [1,10,4,0,9,8,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step276389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step276390⟩, True.intro⟩, True.intro⟩, step276391⟩, True.intro⟩, True.intro⟩, step276392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118806 : Forces 13 101 11 [1,10,4,0,9,8,0,6,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step188879
  decide +kernel

theorem step118807 : Forces 13 101 11 [1,0,4,10,9,8,0,6,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step118808 : Forces 13 101 11 [1,0,4,0,9,8,10,6,7,0,2,3] [] Required := by
  refine priced 10003 [(263,p 0x326292314816a38f1883162882),(790,p 0x19314918a40d1883122082),(789,p 0x10840e1882)] ?_
  decide +kernel

theorem step118809 : Forces 13 101 11 [1,0,4,0,9,8,0,6,7,10,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step64517 : Forces 13 101 10 [1,0,4,0,9,8,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step118805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118806⟩, True.intro⟩, step118807⟩, True.intro⟩, True.intro⟩, step118808⟩, True.intro⟩, True.intro⟩, step118809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118810 : Forces 13 101 11 [1,0,4,0,0,8,9,6,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118811 : Forces 13 101 11 [1,10,4,0,0,8,9,6,7,0,2,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step118812 : Forces 13 101 11 [1,0,4,10,0,8,9,6,7,0,2,3] [] Required := by
  refine priced 10000 [(57,p 0x64c524629031472641481ca31a3082),(1035,p 0x326292314822314818a3122082),(805,p 0x14a50e1882)] ?_
  decide +kernel

theorem step118813 : Forces 13 101 11 [1,0,4,0,10,8,9,6,7,0,2,3] [] Required := by
  refine priced 10003 [(263,p 0x326292314816a38f1883162882),(790,p 0x19314918a40d1883122082),(789,p 0x10840e1882)] ?_
  decide +kernel

theorem step118814 : Forces 13 101 11 [1,0,4,0,0,8,9,6,7,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64518 : Forces 13 101 10 [1,0,4,0,0,8,9,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step118810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118811⟩, True.intro⟩, step118812⟩, step118813⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64519 : Forces 13 101 10 [1,0,4,0,0,8,0,6,7,9,2,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step30453 : Forces 13 101 9 [1,0,4,0,0,8,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step64514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64515⟩, True.intro⟩, step64516⟩, step64517⟩, True.intro⟩, step64518⟩, True.intro⟩, True.intro⟩, step64519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64520 : Forces 13 101 10 [1,0,4,0,0,0,8,6,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f1483162882),(1,p 0xc98a4913cd1083122082),(1,p 0x62943cd14840e1882)] ?_
  decide +kernel

theorem step64521 : Forces 13 101 10 [1,9,4,0,0,0,8,6,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step64522 : Forces 13 101 10 [1,0,4,9,0,0,8,6,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 13 ?_
  decide +kernel

theorem step64523 : Forces 13 101 10 [1,0,4,0,9,0,8,6,7,0,2,3] [] Required := by
  refine priced 10000 [(132,p 0x19314918a40b51c992628f1883162882),(657,p 0x19314918a40b51c992628d1883162882),(132,p 0x19314918a40a51c992628d1883162882),(658,p 0x318c10840e1882)] ?_
  decide +kernel

theorem step118815 : Forces 13 101 11 [1,0,4,0,0,9,8,6,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step118816 : Forces 13 101 11 [1,10,4,0,0,9,8,6,7,0,2,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step118817 : Forces 13 101 11 [1,0,4,10,0,9,8,6,7,0,2,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step118818 : Forces 13 101 11 [1,0,4,0,10,9,8,6,7,0,2,3] [] Required := by
  refine priced 10003 [(263,p 0x326292314816a38f1883162882),(790,p 0x19314918a40d1883122082),(789,p 0x10840e1882)] ?_
  decide +kernel

theorem step118819 : Forces 13 101 11 [1,0,4,0,0,9,8,6,7,10,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step64524 : Forces 13 101 10 [1,0,4,0,0,9,8,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step118815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step118816⟩, True.intro⟩, step118817⟩, step118818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64525 : Forces 13 101 10 [1,0,4,0,0,0,8,6,7,9,2,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step30454 : Forces 13 101 9 [1,0,4,0,0,0,8,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step64520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64521⟩, True.intro⟩, step64522⟩, step64523⟩, step64524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30455 : Forces 13 101 9 [1,0,4,0,0,0,0,6,7,8,2,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step13979 : Forces 13 101 8 [1,0,4,0,0,0,0,6,7,0,2,3] [] Required := by
  refine splitGap ?_ step30449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30450⟩, True.intro⟩, step30451⟩, step30452⟩, step30453⟩, step30454⟩, True.intro⟩, True.intro⟩, step30455⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
