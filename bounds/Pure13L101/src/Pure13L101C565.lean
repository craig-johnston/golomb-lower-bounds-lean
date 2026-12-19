import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step116499 : Forces 13 101 11 [1,3,9,0,0,8,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step116500 : Forces 13 101 11 [1,3,9,10,0,8,0,6,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step185804 : Forces 13 101 12 [1,3,9,0,10,8,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step185805 : Forces 13 101 12 [1,3,9,11,10,8,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185806 : Forces 13 101 12 [1,3,9,0,10,8,11,6,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5c94a42108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step185807 : Forces 13 101 12 [1,3,9,0,10,8,0,6,11,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x16a50739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step185808 : Forces 13 101 12 [1,3,9,0,10,8,0,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116501 : Forces 13 101 11 [1,3,9,0,10,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185805⟩, True.intro⟩, True.intro⟩, step185806⟩, True.intro⟩, step185807⟩, step185808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116502 : Forces 13 101 11 [1,3,9,0,0,8,10,6,0,0,2,5] [] Required := by
  refine priced 10001 [(833,p 0xcae4a5025271e58841842082102),(834,p 0xca64a5025271e58841842082102),(1666,p 0x5d325281a2108)] ?_
  decide +kernel

theorem step116503 : Forces 13 101 11 [1,3,9,0,0,8,0,6,10,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x5a941ce7162108),(1,p 0x1ce7162108)] ?_
  decide +kernel

theorem step116504 : Forces 13 101 11 [1,3,9,0,0,8,0,6,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step62909 : Forces 13 101 10 [1,3,9,0,0,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step116500⟩, step116501⟩, True.intro⟩, step116502⟩, True.intro⟩, step116503⟩, step116504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116505 : Forces 13 101 11 [1,3,0,9,0,8,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116506 : Forces 13 101 11 [1,3,10,9,0,8,0,6,0,0,2,5] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step185809 : Forces 13 101 12 [1,3,0,9,10,8,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185810 : Forces 13 101 12 [1,3,11,9,10,8,0,6,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185811 : Forces 13 101 12 [1,3,0,9,10,8,11,6,0,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step274135 : Forces 13 101 13 [1,3,0,9,10,8,0,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274136 : Forces 13 101 13 [1,3,12,9,10,8,0,6,11,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step274137 : Forces 13 101 13 [1,3,0,9,10,8,12,6,11,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step274138 : Forces 13 101 13 [1,3,0,9,10,8,0,6,11,12,2,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step185812 : Forces 13 101 12 [1,3,0,9,10,8,0,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274137⟩, True.intro⟩, True.intro⟩, step274138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185813 : Forces 13 101 12 [1,3,0,9,10,8,0,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116507 : Forces 13 101 11 [1,3,0,9,10,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185810⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185811⟩, True.intro⟩, step185812⟩, step185813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185814 : Forces 13 101 12 [1,3,0,9,0,8,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185815 : Forces 13 101 12 [1,3,11,9,0,8,10,6,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 24 ?_
  decide +kernel

theorem step274139 : Forces 13 101 13 [1,3,0,9,11,8,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274140 : Forces 13 101 13 [1,3,12,9,11,8,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step274141 : Forces 13 101 13 [1,3,0,9,11,8,10,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274142 : Forces 13 101 13 [1,3,0,9,11,8,10,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185816 : Forces 13 101 12 [1,3,0,9,11,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274141⟩, step274142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274143 : Forces 13 101 13 [1,3,0,9,0,8,10,6,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274144 : Forces 13 101 13 [1,3,12,9,0,8,10,6,11,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step360594 : Forces 13 101 14 [1,3,0,9,12,8,10,6,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360595 : Forces 13 101 14 [1,3,13,9,12,8,10,6,11,0,2,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step360596 : Forces 13 101 14 [1,3,0,9,12,8,10,6,11,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274145 : Forces 13 101 13 [1,3,0,9,12,8,10,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step360594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274146 : Forces 13 101 13 [1,3,0,9,0,8,10,6,11,12,2,5] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step185817 : Forces 13 101 12 [1,3,0,9,0,8,10,6,11,0,2,5] [] Required := by
  refine splitGap ?_ step274143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274144⟩, True.intro⟩, step274145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185818 : Forces 13 101 12 [1,3,0,9,0,8,10,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116508 : Forces 13 101 11 [1,3,0,9,0,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185815⟩, True.intro⟩, step185816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185817⟩, step185818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185819 : Forces 13 101 12 [1,3,0,9,0,8,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step274147 : Forces 13 101 13 [1,3,11,9,0,8,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step274148 : Forces 13 101 13 [1,3,11,9,12,8,0,6,10,0,2,5] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step274149 : Forces 13 101 13 [1,3,11,9,0,8,12,6,10,0,2,5] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step274150 : Forces 13 101 13 [1,3,11,9,0,8,0,6,10,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185820 : Forces 13 101 12 [1,3,11,9,0,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274148⟩, True.intro⟩, step274149⟩, True.intro⟩, True.intro⟩, step274150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274151 : Forces 13 101 13 [1,3,0,9,11,8,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274152 : Forces 13 101 13 [1,3,12,9,11,8,0,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274153 : Forces 13 101 13 [1,3,0,9,11,8,12,6,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274154 : Forces 13 101 13 [1,3,0,9,11,8,0,6,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185821 : Forces 13 101 12 [1,3,0,9,11,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274153⟩, True.intro⟩, True.intro⟩, step274154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274155 : Forces 13 101 13 [1,3,0,9,0,8,11,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274156 : Forces 13 101 13 [1,3,12,9,0,8,11,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step360597 : Forces 13 101 14 [1,3,0,9,12,8,11,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360598 : Forces 13 101 14 [1,3,13,9,12,8,11,6,10,0,2,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step360599 : Forces 13 101 14 [1,3,0,9,12,8,11,6,10,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274157 : Forces 13 101 13 [1,3,0,9,12,8,11,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274158 : Forces 13 101 13 [1,3,0,9,0,8,11,6,10,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185822 : Forces 13 101 12 [1,3,0,9,0,8,11,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274156⟩, True.intro⟩, step274157⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185823 : Forces 13 101 12 [1,3,0,9,0,8,0,6,10,11,2,5] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step116509 : Forces 13 101 11 [1,3,0,9,0,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185820⟩, True.intro⟩, step185821⟩, True.intro⟩, step185822⟩, True.intro⟩, True.intro⟩, step185823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185824 : Forces 13 101 12 [1,3,0,9,0,8,0,6,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185825 : Forces 13 101 12 [1,3,11,9,0,8,0,6,0,10,2,5] [] Required := by
  refine priced 10 [(1,p 0xc9494111ce61a3148),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step360600 : Forces 13 101 14 [1,3,0,9,11,8,0,6,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step360601 : Forces 13 101 14 [1,3,13,9,11,8,0,6,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step360602 : Forces 13 101 14 [1,3,0,9,11,8,13,6,0,10,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step360603 : Forces 13 101 14 [1,3,0,9,11,8,0,6,13,10,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step274159 : Forces 13 101 13 [1,3,0,9,11,8,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step360600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360602⟩, True.intro⟩, step360603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185826 : Forces 13 101 12 [1,3,0,9,11,8,0,6,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step274159
  decide +kernel

theorem step185827 : Forces 13 101 12 [1,3,0,9,0,8,11,6,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step185828 : Forces 13 101 12 [1,3,0,9,0,8,0,6,11,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step116510 : Forces 13 101 11 [1,3,0,9,0,8,0,6,0,10,2,5] [] Required := by
  refine splitGap ?_ step185824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185825⟩, True.intro⟩, step185826⟩, True.intro⟩, step185827⟩, True.intro⟩, step185828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62910 : Forces 13 101 10 [1,3,0,9,0,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116506⟩, True.intro⟩, step116507⟩, True.intro⟩, step116508⟩, True.intro⟩, step116509⟩, step116510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116511 : Forces 13 101 11 [1,3,0,0,9,8,0,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step185829 : Forces 13 101 12 [1,3,10,0,9,8,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step185830 : Forces 13 101 12 [1,3,10,11,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185831 : Forces 13 101 12 [1,3,10,0,9,8,11,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185832 : Forces 13 101 12 [1,3,10,0,9,8,0,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185833 : Forces 13 101 12 [1,3,10,0,9,8,0,6,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116512 : Forces 13 101 11 [1,3,10,0,9,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185830⟩, True.intro⟩, True.intro⟩, step185831⟩, True.intro⟩, step185832⟩, step185833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185834 : Forces 13 101 12 [1,3,0,10,9,8,0,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step185835 : Forces 13 101 12 [1,3,11,10,9,8,0,6,0,0,2,5] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step185836 : Forces 13 101 12 [1,3,0,10,9,8,11,6,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185837 : Forces 13 101 12 [1,3,0,10,9,8,0,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step274160 : Forces 13 101 13 [1,3,0,10,9,8,0,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step274161 : Forces 13 101 13 [1,3,12,10,9,8,0,6,0,11,2,5] [] Required := by
  refine priced 1 [(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step274162 : Forces 13 101 13 [1,3,0,10,9,8,12,6,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step274163 : Forces 13 101 13 [1,3,0,10,9,8,0,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185838 : Forces 13 101 12 [1,3,0,10,9,8,0,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274162⟩, True.intro⟩, step274163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116513 : Forces 13 101 11 [1,3,0,10,9,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185836⟩, True.intro⟩, step185837⟩, step185838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185839 : Forces 13 101 12 [1,3,0,0,9,8,10,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step274164 : Forces 13 101 13 [1,3,11,0,9,8,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step274165 : Forces 13 101 13 [1,3,11,12,9,8,10,6,0,0,2,5] [] Required := by
  refine collision 0 4 4 7 27 ?_
  decide +kernel

theorem step274166 : Forces 13 101 13 [1,3,11,0,9,8,10,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step274167 : Forces 13 101 13 [1,3,11,0,9,8,10,6,0,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185840 : Forces 13 101 12 [1,3,11,0,9,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274166⟩, step274167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274168 : Forces 13 101 13 [1,3,0,11,9,8,10,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274169 : Forces 13 101 13 [1,3,12,11,9,8,10,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step274170 : Forces 13 101 13 [1,3,0,11,9,8,10,6,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step360604 : Forces 13 101 14 [1,3,0,11,9,8,10,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360605 : Forces 13 101 14 [1,3,13,11,9,8,10,6,0,12,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360606 : Forces 13 101 14 [1,3,0,11,9,8,10,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step274171 : Forces 13 101 13 [1,3,0,11,9,8,10,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step360604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185841 : Forces 13 101 12 [1,3,0,11,9,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274170⟩, step274171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185842 : Forces 13 101 12 [1,3,0,0,9,8,10,6,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step185843 : Forces 13 101 12 [1,3,0,0,9,8,10,6,0,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116514 : Forces 13 101 11 [1,3,0,0,9,8,10,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185840⟩, step185841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185842⟩, step185843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185844 : Forces 13 101 12 [1,3,0,0,9,8,0,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step274172 : Forces 13 101 13 [1,3,11,0,9,8,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step360607 : Forces 13 101 14 [1,3,11,12,9,8,0,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step360608 : Forces 13 101 14 [1,3,11,12,9,8,13,6,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step360609 : Forces 13 101 14 [1,3,11,12,9,8,0,6,10,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step274173 : Forces 13 101 13 [1,3,11,12,9,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360608⟩, True.intro⟩, True.intro⟩, step360609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step360610 : Forces 13 101 14 [1,3,11,0,9,8,12,6,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step360611 : Forces 13 101 14 [1,3,11,13,9,8,12,6,10,0,2,5] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step360612 : Forces 13 101 14 [1,3,11,0,9,8,12,6,10,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274174 : Forces 13 101 13 [1,3,11,0,9,8,12,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step360610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step360611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274175 : Forces 13 101 13 [1,3,11,0,9,8,0,6,10,12,2,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step185845 : Forces 13 101 12 [1,3,11,0,9,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274173⟩, True.intro⟩, True.intro⟩, step274174⟩, True.intro⟩, True.intro⟩, step274175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274176 : Forces 13 101 13 [1,3,0,11,9,8,0,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274177 : Forces 13 101 13 [1,3,12,11,9,8,0,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274178 : Forces 13 101 13 [1,3,0,11,9,8,12,6,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step274179 : Forces 13 101 13 [1,3,0,11,9,8,0,6,10,12,2,5] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step185846 : Forces 13 101 12 [1,3,0,11,9,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274178⟩, True.intro⟩, True.intro⟩, step274179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185847 : Forces 13 101 12 [1,3,0,0,9,8,11,6,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step185848 : Forces 13 101 12 [1,3,0,0,9,8,0,6,10,11,2,5] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step116515 : Forces 13 101 11 [1,3,0,0,9,8,0,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185845⟩, step185846⟩, True.intro⟩, True.intro⟩, step185847⟩, True.intro⟩, True.intro⟩, step185848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116516 : Forces 13 101 11 [1,3,0,0,9,8,0,6,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62911 : Forces 13 101 10 [1,3,0,0,9,8,0,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116512⟩, step116513⟩, True.intro⟩, True.intro⟩, step116514⟩, True.intro⟩, step116515⟩, step116516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116517 : Forces 13 101 11 [1,3,0,0,0,8,9,6,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step116518 : Forces 13 101 11 [1,3,10,0,0,8,9,6,0,0,2,5] [] Required := by
  refine priced 10001 [(833,p 0xcae4a5025271e58841842082102),(834,p 0xca64a5025271e58841842082102),(1666,p 0x5d325281a2108)] ?_
  decide +kernel

theorem step185849 : Forces 13 101 12 [1,3,0,10,0,8,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step185850 : Forces 13 101 12 [1,3,11,10,0,8,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step274180 : Forces 13 101 13 [1,3,0,10,11,8,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274181 : Forces 13 101 13 [1,3,12,10,11,8,9,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step360613 : Forces 13 101 14 [1,3,0,10,11,8,9,6,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360614 : Forces 13 101 14 [1,3,13,10,11,8,9,6,12,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360615 : Forces 13 101 14 [1,3,0,10,11,8,9,6,12,13,2,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step274182 : Forces 13 101 13 [1,3,0,10,11,8,9,6,12,0,2,5] [] Required := by
  refine splitGap ?_ step360613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274183 : Forces 13 101 13 [1,3,0,10,11,8,9,6,0,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185851 : Forces 13 101 12 [1,3,0,10,11,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274182⟩, step274183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185852 : Forces 13 101 12 [1,3,0,10,0,8,9,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step274184 : Forces 13 101 13 [1,3,0,10,0,8,9,6,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step274185 : Forces 13 101 13 [1,3,12,10,0,8,9,6,0,11,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step409726 : Forces 13 101 15 [1,3,0,10,12,8,9,6,0,11,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409727 : Forces 13 101 15 [1,3,14,10,12,8,9,6,0,11,2,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step409728 : Forces 13 101 15 [1,3,0,10,12,8,9,6,14,11,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step360616 : Forces 13 101 14 [1,3,0,10,12,8,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step409726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274186 : Forces 13 101 13 [1,3,0,10,12,8,9,6,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step360616
  decide +kernel

theorem step274187 : Forces 13 101 13 [1,3,0,10,0,8,9,6,12,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step185853 : Forces 13 101 12 [1,3,0,10,0,8,9,6,0,11,2,5] [] Required := by
  refine splitGap ?_ step274184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274185⟩, True.intro⟩, step274186⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116519 : Forces 13 101 11 [1,3,0,10,0,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185850⟩, True.intro⟩, step185851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185852⟩, step185853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185854 : Forces 13 101 12 [1,3,0,0,10,8,9,6,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step185855 : Forces 13 101 12 [1,3,11,0,10,8,9,6,0,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step274188 : Forces 13 101 13 [1,3,0,11,10,8,9,6,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step274189 : Forces 13 101 13 [1,3,12,11,10,8,9,6,0,0,2,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step274190 : Forces 13 101 13 [1,3,0,11,10,8,9,6,12,0,2,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step360617 : Forces 13 101 14 [1,3,0,11,10,8,9,6,0,12,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step360618 : Forces 13 101 14 [1,3,13,11,10,8,9,6,0,12,2,5] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step360619 : Forces 13 101 14 [1,3,0,11,10,8,9,6,13,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step274191 : Forces 13 101 13 [1,3,0,11,10,8,9,6,0,12,2,5] [] Required := by
  refine splitGap ?_ step360617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185856 : Forces 13 101 12 [1,3,0,11,10,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step274188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274190⟩, step274191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185857 : Forces 13 101 12 [1,3,0,0,10,8,9,6,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step185858 : Forces 13 101 12 [1,3,0,0,10,8,9,6,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116520 : Forces 13 101 11 [1,3,0,0,10,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step185854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185855⟩, step185856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185857⟩, step185858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185859 : Forces 13 101 12 [1,3,0,0,0,8,9,6,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185860 : Forces 13 101 12 [1,3,11,0,0,8,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step274192 : Forces 13 101 13 [1,3,0,11,0,8,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274193 : Forces 13 101 13 [1,3,12,11,0,8,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274194 : Forces 13 101 13 [1,3,0,11,12,8,9,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step274195 : Forces 13 101 13 [1,3,0,11,0,8,9,6,10,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step185861 : Forces 13 101 12 [1,3,0,11,0,8,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274193⟩, True.intro⟩, step274194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274196 : Forces 13 101 13 [1,3,0,0,11,8,9,6,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274197 : Forces 13 101 13 [1,3,12,0,11,8,9,6,10,0,2,5] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step274198 : Forces 13 101 13 [1,3,0,12,11,8,9,6,10,0,2,5] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step274199 : Forces 13 101 13 [1,3,0,0,11,8,9,6,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185862 : Forces 13 101 12 [1,3,0,0,11,8,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step274196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274197⟩, step274198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185863 : Forces 13 101 12 [1,3,0,0,0,8,9,6,10,11,2,5] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step116521 : Forces 13 101 11 [1,3,0,0,0,8,9,6,10,0,2,5] [] Required := by
  refine splitGap ?_ step185859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185860⟩, step185861⟩, step185862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116522 : Forces 13 101 11 [1,3,0,0,0,8,9,6,0,10,2,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step62912 : Forces 13 101 10 [1,3,0,0,0,8,9,6,0,0,2,5] [] Required := by
  refine splitGap ?_ step116517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116518⟩, step116519⟩, step116520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step116521⟩, step116522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116523 : Forces 13 101 11 [1,3,0,0,0,8,0,6,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step185864 : Forces 13 101 12 [1,3,10,0,0,8,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step274200 : Forces 13 101 13 [1,3,10,11,0,8,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step445352 : Forces 13 101 17 [1,3,10,11,12,8,0,6,9,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445353 : Forces 13 101 17 [1,3,10,11,12,8,16,6,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step445354 : Forces 13 101 17 [1,3,10,11,12,8,0,6,9,16,2,5] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step434658 : Forces 13 101 16 [1,3,10,11,12,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step445352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445353⟩, True.intro⟩, True.intro⟩, step445354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409729 : Forces 13 101 15 [1,3,10,11,12,8,0,6,9,0,2,5] [] Required := by
  refine advance 7 9 ?_ step434658
  decide +kernel

theorem step360620 : Forces 13 101 14 [1,3,10,11,12,8,0,6,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409729
  decide +kernel

theorem step274201 : Forces 13 101 13 [1,3,10,11,12,8,0,6,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360620
  decide +kernel

theorem step274202 : Forces 13 101 13 [1,3,10,11,0,8,12,6,9,0,2,5] [] Required := by
  refine priced 4 [(1,p 0x1929491a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step274203 : Forces 13 101 13 [1,3,10,11,0,8,0,6,9,12,2,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step185865 : Forces 13 101 12 [1,3,10,11,0,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274201⟩, True.intro⟩, step274202⟩, True.intro⟩, True.intro⟩, step274203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274204 : Forces 13 101 13 [1,3,10,0,11,8,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step445355 : Forces 13 101 17 [1,3,10,12,11,8,0,6,9,0,2,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445356 : Forces 13 101 17 [1,3,10,12,11,8,16,6,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step445357 : Forces 13 101 17 [1,3,10,12,11,8,0,6,9,16,2,5] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step434659 : Forces 13 101 16 [1,3,10,12,11,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step445355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445356⟩, True.intro⟩, True.intro⟩, step445357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409730 : Forces 13 101 15 [1,3,10,12,11,8,0,6,9,0,2,5] [] Required := by
  refine advance 7 9 ?_ step434659
  decide +kernel

theorem step360621 : Forces 13 101 14 [1,3,10,12,11,8,0,6,9,0,2,5] [] Required := by
  refine advance 0 3 ?_ step409730
  decide +kernel

theorem step274205 : Forces 13 101 13 [1,3,10,12,11,8,0,6,9,0,2,5] [] Required := by
  refine advance 1 3 ?_ step360621
  decide +kernel

theorem step274206 : Forces 13 101 13 [1,3,10,0,11,8,12,6,9,0,2,5] [] Required := by
  refine priced 2 [(1,p 0xb5282108),(1,p 0x2108)] ?_
  decide +kernel

theorem step274207 : Forces 13 101 13 [1,3,10,0,11,8,0,6,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185866 : Forces 13 101 12 [1,3,10,0,11,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step274205⟩, True.intro⟩, True.intro⟩, step274206⟩, True.intro⟩, True.intro⟩, step274207⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185867 : Forces 13 101 12 [1,3,10,0,0,8,11,6,9,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x2d4a162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step185868 : Forces 13 101 12 [1,3,10,0,0,8,0,6,9,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step116524 : Forces 13 101 11 [1,3,10,0,0,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185865⟩, step185866⟩, True.intro⟩, step185867⟩, True.intro⟩, True.intro⟩, step185868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185869 : Forces 13 101 12 [1,3,0,10,0,8,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step185870 : Forces 13 101 12 [1,3,11,10,0,8,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274208 : Forces 13 101 13 [1,3,0,10,11,8,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274209 : Forces 13 101 13 [1,3,12,10,11,8,0,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360622 : Forces 13 101 14 [1,3,0,10,11,8,12,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360623 : Forces 13 101 14 [1,3,13,10,11,8,12,6,9,0,2,5] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step360624 : Forces 13 101 14 [1,3,0,10,11,8,12,6,9,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step274210 : Forces 13 101 13 [1,3,0,10,11,8,12,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274211 : Forces 13 101 13 [1,3,0,10,11,8,0,6,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185871 : Forces 13 101 12 [1,3,0,10,11,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274210⟩, True.intro⟩, True.intro⟩, step274211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274212 : Forces 13 101 13 [1,3,0,10,0,8,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274213 : Forces 13 101 13 [1,3,12,10,0,8,11,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360625 : Forces 13 101 14 [1,3,0,10,12,8,11,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360626 : Forces 13 101 14 [1,3,13,10,12,8,11,6,9,0,2,5] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step360627 : Forces 13 101 14 [1,3,0,10,12,8,11,6,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274214 : Forces 13 101 13 [1,3,0,10,12,8,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274215 : Forces 13 101 13 [1,3,0,10,0,8,11,6,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185872 : Forces 13 101 12 [1,3,0,10,0,8,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274213⟩, True.intro⟩, step274214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185873 : Forces 13 101 12 [1,3,0,10,0,8,0,6,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step116525 : Forces 13 101 11 [1,3,0,10,0,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185870⟩, True.intro⟩, step185871⟩, True.intro⟩, step185872⟩, True.intro⟩, True.intro⟩, step185873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185874 : Forces 13 101 12 [1,3,0,0,10,8,0,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step185875 : Forces 13 101 12 [1,3,11,0,10,8,0,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274216 : Forces 13 101 13 [1,3,0,11,10,8,0,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step274217 : Forces 13 101 13 [1,3,12,11,10,8,0,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step274218 : Forces 13 101 13 [1,3,0,11,10,8,12,6,9,0,2,5] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step274219 : Forces 13 101 13 [1,3,0,11,10,8,0,6,9,12,2,5] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185876 : Forces 13 101 12 [1,3,0,11,10,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274217⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274218⟩, True.intro⟩, True.intro⟩, step274219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274220 : Forces 13 101 13 [1,3,0,0,10,8,11,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274221 : Forces 13 101 13 [1,3,12,0,10,8,11,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360628 : Forces 13 101 14 [1,3,0,12,10,8,11,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360629 : Forces 13 101 14 [1,3,13,12,10,8,11,6,9,0,2,5] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step360630 : Forces 13 101 14 [1,3,0,12,10,8,11,6,9,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274222 : Forces 13 101 13 [1,3,0,12,10,8,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360630⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274223 : Forces 13 101 13 [1,3,0,0,10,8,11,6,9,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step185877 : Forces 13 101 12 [1,3,0,0,10,8,11,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274221⟩, step274222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185878 : Forces 13 101 12 [1,3,0,0,10,8,0,6,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step116526 : Forces 13 101 11 [1,3,0,0,10,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185875⟩, step185876⟩, True.intro⟩, True.intro⟩, step185877⟩, True.intro⟩, True.intro⟩, step185878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185879 : Forces 13 101 12 [1,3,0,0,0,8,10,6,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step185880 : Forces 13 101 12 [1,3,11,0,0,8,10,6,9,0,2,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step274224 : Forces 13 101 13 [1,3,0,11,0,8,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step274225 : Forces 13 101 13 [1,3,12,11,0,8,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360631 : Forces 13 101 14 [1,3,0,11,12,8,10,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360632 : Forces 13 101 14 [1,3,13,11,12,8,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step360633 : Forces 13 101 14 [1,3,0,11,12,8,10,6,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step274226 : Forces 13 101 13 [1,3,0,11,12,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274227 : Forces 13 101 13 [1,3,0,11,0,8,10,6,9,12,2,5] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step185881 : Forces 13 101 12 [1,3,0,11,0,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274225⟩, True.intro⟩, step274226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274228 : Forces 13 101 13 [1,3,0,0,11,8,10,6,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step274229 : Forces 13 101 13 [1,3,12,0,11,8,10,6,9,0,2,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step360634 : Forces 13 101 14 [1,3,0,12,11,8,10,6,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step360635 : Forces 13 101 14 [1,3,13,12,11,8,10,6,9,0,2,5] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step360636 : Forces 13 101 14 [1,3,0,12,11,8,10,6,9,13,2,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step274230 : Forces 13 101 13 [1,3,0,12,11,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step360634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step360635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step360636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step274231 : Forces 13 101 13 [1,3,0,0,11,8,10,6,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step185882 : Forces 13 101 12 [1,3,0,0,11,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step274228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step274229⟩, step274230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step274231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step185883 : Forces 13 101 12 [1,3,0,0,0,8,10,6,9,11,2,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step116527 : Forces 13 101 11 [1,3,0,0,0,8,10,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step185879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185880⟩, step185881⟩, step185882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step116528 : Forces 13 101 11 [1,3,0,0,0,8,0,6,9,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step62913 : Forces 13 101 10 [1,3,0,0,0,8,0,6,9,0,2,5] [] Required := by
  refine splitGap ?_ step116523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step116524⟩, step116525⟩, step116526⟩, True.intro⟩, step116527⟩, True.intro⟩, True.intro⟩, step116528⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
