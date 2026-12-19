import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step94364 : Forces 13 101 10 [3,1,0,5,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step94365 : Forces 13 101 10 [3,1,9,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(251,p 0x32c9894154d118a40c51862882942),(171,p 0x32c9894134d118a40c51862882942),(251,p 0x32c94941344f14a40a51852882942),(164,p 0x196494a09a278a520528c2944),(178,p 0x65525282689e2948),(105,p 0x65525282289a2948),(171,p 0x195494a08a2314a),(181,p 0x195494a089e314a),(101,p 0x194c94a089e314a),(4,p 0x6494a489e314a),(177,p 0x5c94a489e314a),(321,p 0x94a479a294a)] ?_
  decide +kernel

theorem step158600 : Forces 13 101 11 [3,1,0,5,9,0,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step158601 : Forces 13 101 11 [3,1,10,5,9,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step242214 : Forces 13 101 12 [3,1,0,5,9,10,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step242215 : Forces 13 101 12 [3,1,11,5,9,10,0,7,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step337820 : Forces 13 101 13 [3,1,0,5,9,10,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337821 : Forces 13 101 13 [3,1,12,5,9,10,11,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step337822 : Forces 13 101 13 [3,1,0,5,9,10,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step337823 : Forces 13 101 13 [3,1,0,5,9,10,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242216 : Forces 13 101 12 [3,1,0,5,9,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step337820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337822⟩, step337823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337824 : Forces 13 101 13 [3,1,0,5,9,10,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337825 : Forces 13 101 13 [3,1,12,5,9,10,0,7,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337826 : Forces 13 101 13 [3,1,0,5,9,10,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step337827 : Forces 13 101 13 [3,1,0,5,9,10,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242217 : Forces 13 101 12 [3,1,0,5,9,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step337824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337825⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337826⟩, True.intro⟩, True.intro⟩, step337827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242218 : Forces 13 101 12 [3,1,0,5,9,10,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step158602 : Forces 13 101 11 [3,1,0,5,9,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242216⟩, True.intro⟩, step242217⟩, step242218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242219 : Forces 13 101 12 [3,1,0,5,9,0,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242220 : Forces 13 101 12 [3,1,11,5,9,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step337828 : Forces 13 101 13 [3,1,0,5,9,11,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337829 : Forces 13 101 13 [3,1,12,5,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step397798 : Forces 13 101 14 [3,1,0,5,9,11,10,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397799 : Forces 13 101 14 [3,1,13,5,9,11,10,7,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397800 : Forces 13 101 14 [3,1,0,5,9,11,10,7,12,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step337830 : Forces 13 101 13 [3,1,0,5,9,11,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step397798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337831 : Forces 13 101 13 [3,1,0,5,9,11,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242221 : Forces 13 101 12 [3,1,0,5,9,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step337828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337830⟩, step337831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337832 : Forces 13 101 13 [3,1,0,5,9,0,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337833 : Forces 13 101 13 [3,1,12,5,9,0,10,7,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step397801 : Forces 13 101 14 [3,1,0,5,9,12,10,7,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397802 : Forces 13 101 14 [3,1,13,5,9,12,10,7,11,0,6,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step397803 : Forces 13 101 14 [3,1,0,5,9,12,10,7,11,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step337834 : Forces 13 101 13 [3,1,0,5,9,12,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step397801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337835 : Forces 13 101 13 [3,1,0,5,9,0,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242222 : Forces 13 101 12 [3,1,0,5,9,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step337832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337833⟩, True.intro⟩, True.intro⟩, step337834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242223 : Forces 13 101 12 [3,1,0,5,9,0,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158603 : Forces 13 101 11 [3,1,0,5,9,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242220⟩, True.intro⟩, True.intro⟩, step242221⟩, True.intro⟩, True.intro⟩, step242222⟩, step242223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242224 : Forces 13 101 12 [3,1,0,5,9,0,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242225 : Forces 13 101 12 [3,1,11,5,9,0,0,7,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step337836 : Forces 13 101 13 [3,1,0,5,9,11,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337837 : Forces 13 101 13 [3,1,12,5,9,11,0,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step397804 : Forces 13 101 14 [3,1,0,5,9,11,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397805 : Forces 13 101 14 [3,1,13,5,9,11,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397806 : Forces 13 101 14 [3,1,0,5,9,11,12,7,10,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step337838 : Forces 13 101 13 [3,1,0,5,9,11,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step397804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337839 : Forces 13 101 13 [3,1,0,5,9,11,0,7,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242226 : Forces 13 101 12 [3,1,0,5,9,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step337836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337838⟩, True.intro⟩, True.intro⟩, step337839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337840 : Forces 13 101 13 [3,1,0,5,9,0,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337841 : Forces 13 101 13 [3,1,12,5,9,0,11,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step397807 : Forces 13 101 14 [3,1,0,5,9,12,11,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397808 : Forces 13 101 14 [3,1,13,5,9,12,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397809 : Forces 13 101 14 [3,1,0,5,9,12,11,7,10,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step337842 : Forces 13 101 13 [3,1,0,5,9,12,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step397807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337843 : Forces 13 101 13 [3,1,0,5,9,0,11,7,10,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242227 : Forces 13 101 12 [3,1,0,5,9,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step337840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337841⟩, True.intro⟩, True.intro⟩, step337842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242228 : Forces 13 101 12 [3,1,0,5,9,0,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158604 : Forces 13 101 11 [3,1,0,5,9,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step242224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242225⟩, True.intro⟩, True.intro⟩, step242226⟩, step242227⟩, True.intro⟩, True.intro⟩, step242228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242229 : Forces 13 101 12 [3,1,0,5,9,0,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242230 : Forces 13 101 12 [3,1,11,5,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step337844 : Forces 13 101 13 [3,1,0,5,9,11,0,7,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337845 : Forces 13 101 13 [3,1,12,5,9,11,0,7,0,10,6,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step397810 : Forces 13 101 14 [3,1,0,5,9,11,12,7,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397811 : Forces 13 101 14 [3,1,13,5,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step397812 : Forces 13 101 14 [3,1,0,5,9,11,12,7,13,10,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step337846 : Forces 13 101 13 [3,1,0,5,9,11,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step397810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397813 : Forces 13 101 14 [3,1,0,5,9,11,0,7,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step397814 : Forces 13 101 14 [3,1,13,5,9,11,0,7,12,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step397815 : Forces 13 101 14 [3,1,0,5,9,11,13,7,12,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step337847 : Forces 13 101 13 [3,1,0,5,9,11,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step397813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242231 : Forces 13 101 12 [3,1,0,5,9,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step337844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337846⟩, True.intro⟩, step337847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242232 : Forces 13 101 12 [3,1,0,5,9,0,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step242233 : Forces 13 101 12 [3,1,0,5,9,0,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step158605 : Forces 13 101 11 [3,1,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step242229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242230⟩, True.intro⟩, True.intro⟩, step242231⟩, step242232⟩, True.intro⟩, step242233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94366 : Forces 13 101 10 [3,1,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step158600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158601⟩, True.intro⟩, True.intro⟩, step158602⟩, step158603⟩, True.intro⟩, step158604⟩, step158605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158606 : Forces 13 101 11 [3,1,0,5,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step158607 : Forces 13 101 11 [3,1,10,5,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step242234 : Forces 13 101 12 [3,1,0,5,10,9,0,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step242235 : Forces 13 101 12 [3,1,11,5,10,9,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step337848 : Forces 13 101 13 [3,1,0,5,10,9,11,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337849 : Forces 13 101 13 [3,1,12,5,10,9,11,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step337850 : Forces 13 101 13 [3,1,0,5,10,9,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step337851 : Forces 13 101 13 [3,1,0,5,10,9,11,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242236 : Forces 13 101 12 [3,1,0,5,10,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step337848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337850⟩, step337851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337852 : Forces 13 101 13 [3,1,0,5,10,9,0,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337853 : Forces 13 101 13 [3,1,12,5,10,9,0,7,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337854 : Forces 13 101 13 [3,1,0,5,10,9,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step337855 : Forces 13 101 13 [3,1,0,5,10,9,0,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242237 : Forces 13 101 12 [3,1,0,5,10,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step337852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337854⟩, True.intro⟩, True.intro⟩, step337855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242238 : Forces 13 101 12 [3,1,0,5,10,9,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step158608 : Forces 13 101 11 [3,1,0,5,10,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242236⟩, True.intro⟩, step242237⟩, step242238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242239 : Forces 13 101 12 [3,1,0,5,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step242240 : Forces 13 101 12 [3,1,11,5,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step337856 : Forces 13 101 13 [3,1,0,5,11,9,10,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337857 : Forces 13 101 13 [3,1,12,5,11,9,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step337858 : Forces 13 101 13 [3,1,0,5,11,9,10,7,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step337859 : Forces 13 101 13 [3,1,0,5,11,9,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242241 : Forces 13 101 12 [3,1,0,5,11,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step337856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337858⟩, step337859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337860 : Forces 13 101 13 [3,1,0,5,0,9,10,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337861 : Forces 13 101 13 [3,1,12,5,0,9,10,7,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337862 : Forces 13 101 13 [3,1,0,5,12,9,10,7,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337863 : Forces 13 101 13 [3,1,0,5,0,9,10,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242242 : Forces 13 101 12 [3,1,0,5,0,9,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step337860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337861⟩, True.intro⟩, step337862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242243 : Forces 13 101 12 [3,1,0,5,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step158609 : Forces 13 101 11 [3,1,0,5,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242240⟩, True.intro⟩, step242241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242242⟩, step242243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242244 : Forces 13 101 12 [3,1,0,5,0,9,0,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242245 : Forces 13 101 12 [3,1,11,5,0,9,0,7,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step337864 : Forces 13 101 13 [3,1,0,5,11,9,0,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337865 : Forces 13 101 13 [3,1,12,5,11,9,0,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step397816 : Forces 13 101 14 [3,1,0,5,11,9,12,7,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397817 : Forces 13 101 14 [3,1,13,5,11,9,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step397818 : Forces 13 101 14 [3,1,0,5,11,9,12,7,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step337866 : Forces 13 101 13 [3,1,0,5,11,9,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step397816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337867 : Forces 13 101 13 [3,1,0,5,11,9,0,7,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step242246 : Forces 13 101 12 [3,1,0,5,11,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step337864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337865⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337866⟩, True.intro⟩, True.intro⟩, step337867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337868 : Forces 13 101 13 [3,1,0,5,0,9,11,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337869 : Forces 13 101 13 [3,1,12,5,0,9,11,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337870 : Forces 13 101 13 [3,1,0,5,12,9,11,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337871 : Forces 13 101 13 [3,1,0,5,0,9,11,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242247 : Forces 13 101 12 [3,1,0,5,0,9,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step337868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337869⟩, True.intro⟩, step337870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242248 : Forces 13 101 12 [3,1,0,5,0,9,0,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158610 : Forces 13 101 11 [3,1,0,5,0,9,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step242244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242245⟩, True.intro⟩, step242246⟩, True.intro⟩, step242247⟩, True.intro⟩, True.intro⟩, step242248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242249 : Forces 13 101 12 [3,1,0,5,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242250 : Forces 13 101 12 [3,1,11,5,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step242251 : Forces 13 101 12 [3,1,0,5,11,9,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step242252 : Forces 13 101 12 [3,1,0,5,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step242253 : Forces 13 101 12 [3,1,0,5,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step158611 : Forces 13 101 11 [3,1,0,5,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step242249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242250⟩, True.intro⟩, step242251⟩, True.intro⟩, step242252⟩, True.intro⟩, step242253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94367 : Forces 13 101 10 [3,1,0,5,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step158606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158607⟩, True.intro⟩, step158608⟩, True.intro⟩, step158609⟩, True.intro⟩, step158610⟩, step158611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158612 : Forces 13 101 11 [3,1,0,5,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step158613 : Forces 13 101 11 [3,1,10,5,0,0,9,7,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 16 ?_
  decide +kernel

theorem step242254 : Forces 13 101 12 [3,1,0,5,10,0,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step242255 : Forces 13 101 12 [3,1,11,5,10,0,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step337872 : Forces 13 101 13 [3,1,0,5,10,11,9,7,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step337873 : Forces 13 101 13 [3,1,12,5,10,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step397819 : Forces 13 101 14 [3,1,0,5,10,11,9,7,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397820 : Forces 13 101 14 [3,1,13,5,10,11,9,7,12,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step397821 : Forces 13 101 14 [3,1,0,5,10,11,9,7,12,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step337874 : Forces 13 101 13 [3,1,0,5,10,11,9,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step397819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337875 : Forces 13 101 13 [3,1,0,5,10,11,9,7,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242256 : Forces 13 101 12 [3,1,0,5,10,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step337872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337874⟩, step337875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337876 : Forces 13 101 13 [3,1,0,5,10,0,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337877 : Forces 13 101 13 [3,1,12,5,10,0,9,7,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337878 : Forces 13 101 13 [3,1,0,5,10,12,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337879 : Forces 13 101 13 [3,1,0,5,10,0,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242257 : Forces 13 101 12 [3,1,0,5,10,0,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step337876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337877⟩, True.intro⟩, True.intro⟩, step337878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337880 : Forces 13 101 13 [3,1,0,5,10,0,9,7,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step337881 : Forces 13 101 13 [3,1,12,5,10,0,9,7,0,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step397822 : Forces 13 101 14 [3,1,0,5,10,12,9,7,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397823 : Forces 13 101 14 [3,1,13,5,10,12,9,7,0,11,6,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step397824 : Forces 13 101 14 [3,1,0,5,10,12,9,7,13,11,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step337882 : Forces 13 101 13 [3,1,0,5,10,12,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step397822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337883 : Forces 13 101 13 [3,1,0,5,10,0,9,7,12,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step242258 : Forces 13 101 12 [3,1,0,5,10,0,9,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step337880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337881⟩, True.intro⟩, True.intro⟩, step337882⟩, True.intro⟩, True.intro⟩, step337883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158614 : Forces 13 101 11 [3,1,0,5,10,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242255⟩, True.intro⟩, True.intro⟩, step242256⟩, True.intro⟩, True.intro⟩, step242257⟩, step242258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242259 : Forces 13 101 12 [3,1,0,5,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step242260 : Forces 13 101 12 [3,1,11,5,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step242261 : Forces 13 101 12 [3,1,0,5,11,10,9,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337884 : Forces 13 101 13 [3,1,0,5,0,10,9,7,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337885 : Forces 13 101 13 [3,1,12,5,0,10,9,7,11,0,6,2] [] Required := by
  refine collision 1 4 7 9 18 ?_
  decide +kernel

theorem step337886 : Forces 13 101 13 [3,1,0,5,12,10,9,7,11,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337887 : Forces 13 101 13 [3,1,0,5,0,10,9,7,11,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step242262 : Forces 13 101 12 [3,1,0,5,0,10,9,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step337884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337885⟩, True.intro⟩, step337886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242263 : Forces 13 101 12 [3,1,0,5,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step158615 : Forces 13 101 11 [3,1,0,5,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step242259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242260⟩, True.intro⟩, step242261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242262⟩, step242263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242264 : Forces 13 101 12 [3,1,0,5,0,0,9,7,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step242265 : Forces 13 101 12 [3,1,11,5,0,0,9,7,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 17 ?_
  decide +kernel

theorem step242266 : Forces 13 101 12 [3,1,0,5,11,0,9,7,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step337888 : Forces 13 101 13 [3,1,0,5,0,11,9,7,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337889 : Forces 13 101 13 [3,1,12,5,0,11,9,7,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step337890 : Forces 13 101 13 [3,1,0,5,12,11,9,7,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step337891 : Forces 13 101 13 [3,1,0,5,0,11,9,7,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step242267 : Forces 13 101 12 [3,1,0,5,0,11,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step337888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337889⟩, True.intro⟩, step337890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242268 : Forces 13 101 12 [3,1,0,5,0,0,9,7,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158616 : Forces 13 101 11 [3,1,0,5,0,0,9,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step242264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242265⟩, True.intro⟩, step242266⟩, step242267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158617 : Forces 13 101 11 [3,1,0,5,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step94368 : Forces 13 101 10 [3,1,0,5,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step158612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158613⟩, True.intro⟩, step158614⟩, step158615⟩, True.intro⟩, True.intro⟩, step158616⟩, step158617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158618 : Forces 13 101 11 [3,1,0,5,0,0,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step158619 : Forces 13 101 11 [3,1,10,5,0,0,0,7,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 16 ?_
  decide +kernel

theorem step242269 : Forces 13 101 12 [3,1,0,5,10,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step242270 : Forces 13 101 12 [3,1,11,5,10,0,0,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step337892 : Forces 13 101 13 [3,1,0,5,10,11,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step337893 : Forces 13 101 13 [3,1,12,5,10,11,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step397825 : Forces 13 101 14 [3,1,0,5,10,11,12,7,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step397826 : Forces 13 101 14 [3,1,13,5,10,11,12,7,9,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step397827 : Forces 13 101 14 [3,1,0,5,10,11,12,7,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step337894 : Forces 13 101 13 [3,1,0,5,10,11,12,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step397825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337895 : Forces 13 101 13 [3,1,0,5,10,11,0,7,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step242271 : Forces 13 101 12 [3,1,0,5,10,11,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step337892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337894⟩, True.intro⟩, True.intro⟩, step337895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337896 : Forces 13 101 13 [3,1,0,5,10,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step337897 : Forces 13 101 13 [3,1,12,5,10,0,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337898 : Forces 13 101 13 [3,1,0,5,10,12,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337899 : Forces 13 101 13 [3,1,0,5,10,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242272 : Forces 13 101 12 [3,1,0,5,10,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step337896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337897⟩, True.intro⟩, True.intro⟩, step337898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242273 : Forces 13 101 12 [3,1,0,5,10,0,0,7,9,11,6,2] [] Required := by
  refine priced 10001 [(769,p 0x154c831439882c518828c2),(385,p 0x1344731431882c518820c2)] ?_
  decide +kernel

theorem step158620 : Forces 13 101 11 [3,1,0,5,10,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step242269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242270⟩, True.intro⟩, True.intro⟩, step242271⟩, step242272⟩, True.intro⟩, True.intro⟩, step242273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242274 : Forces 13 101 12 [3,1,0,5,0,10,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242275 : Forces 13 101 12 [3,1,11,5,0,10,0,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step242276 : Forces 13 101 12 [3,1,0,5,11,10,0,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337900 : Forces 13 101 13 [3,1,0,5,0,10,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337901 : Forces 13 101 13 [3,1,12,5,0,10,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337902 : Forces 13 101 13 [3,1,0,5,12,10,11,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step337903 : Forces 13 101 13 [3,1,0,5,0,10,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step242277 : Forces 13 101 12 [3,1,0,5,0,10,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step337900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337901⟩, True.intro⟩, step337902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337904 : Forces 13 101 13 [3,1,0,5,0,10,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337905 : Forces 13 101 13 [3,1,12,5,0,10,0,7,9,11,6,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step337906 : Forces 13 101 13 [3,1,0,5,12,10,0,7,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step337907 : Forces 13 101 13 [3,1,0,5,0,10,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step242278 : Forces 13 101 12 [3,1,0,5,0,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step337904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337905⟩, True.intro⟩, step337906⟩, True.intro⟩, step337907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158621 : Forces 13 101 11 [3,1,0,5,0,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step242274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242275⟩, True.intro⟩, step242276⟩, True.intro⟩, step242277⟩, True.intro⟩, True.intro⟩, step242278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242279 : Forces 13 101 12 [3,1,0,5,0,0,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step242280 : Forces 13 101 12 [3,1,11,5,0,0,10,7,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step242281 : Forces 13 101 12 [3,1,0,5,11,0,10,7,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step337908 : Forces 13 101 13 [3,1,0,5,0,11,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step337909 : Forces 13 101 13 [3,1,12,5,0,11,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step337910 : Forces 13 101 13 [3,1,0,5,12,11,10,7,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step337911 : Forces 13 101 13 [3,1,0,5,0,11,10,7,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step242282 : Forces 13 101 12 [3,1,0,5,0,11,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step337908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337909⟩, True.intro⟩, step337910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242283 : Forces 13 101 12 [3,1,0,5,0,0,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step158622 : Forces 13 101 11 [3,1,0,5,0,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step242279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242280⟩, True.intro⟩, step242281⟩, step242282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step242283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158623 : Forces 13 101 11 [3,1,0,5,0,0,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94369 : Forces 13 101 10 [3,1,0,5,0,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step158618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158619⟩, True.intro⟩, step158620⟩, step158621⟩, step158622⟩, True.intro⟩, True.intro⟩, step158623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158624 : Forces 13 101 11 [3,1,0,5,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step158625 : Forces 13 101 11 [3,1,10,5,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step158626 : Forces 13 101 11 [3,1,0,5,10,0,0,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step242284 : Forces 13 101 12 [3,1,0,5,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step242285 : Forces 13 101 12 [3,1,11,5,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step337912 : Forces 13 101 13 [3,1,0,5,11,10,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step337913 : Forces 13 101 13 [3,1,12,5,11,10,0,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step397828 : Forces 13 101 14 [3,1,0,5,11,10,12,7,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397829 : Forces 13 101 14 [3,1,13,5,11,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397830 : Forces 13 101 14 [3,1,0,5,11,10,12,7,13,9,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step337914 : Forces 13 101 13 [3,1,0,5,11,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step397828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337915 : Forces 13 101 13 [3,1,0,5,11,10,0,7,12,9,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step242286 : Forces 13 101 12 [3,1,0,5,11,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step337912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337914⟩, True.intro⟩, step337915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337916 : Forces 13 101 13 [3,1,0,5,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step337917 : Forces 13 101 13 [3,1,12,5,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337918 : Forces 13 101 13 [3,1,0,5,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337919 : Forces 13 101 13 [3,1,0,5,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step242287 : Forces 13 101 12 [3,1,0,5,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step337916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337917⟩, True.intro⟩, step337918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step337919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step337920 : Forces 13 101 13 [3,1,0,5,0,10,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step337921 : Forces 13 101 13 [3,1,12,5,0,10,0,7,11,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step337922 : Forces 13 101 13 [3,1,0,5,12,10,0,7,11,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step337923 : Forces 13 101 13 [3,1,0,5,0,10,12,7,11,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step242288 : Forces 13 101 12 [3,1,0,5,0,10,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step337920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step337921⟩, True.intro⟩, step337922⟩, True.intro⟩, step337923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158627 : Forces 13 101 11 [3,1,0,5,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step242284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242285⟩, True.intro⟩, step242286⟩, True.intro⟩, step242287⟩, True.intro⟩, step242288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158628 : Forces 13 101 11 [3,1,0,5,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step158629 : Forces 13 101 11 [3,1,0,5,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step94370 : Forces 13 101 10 [3,1,0,5,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step158624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158625⟩, True.intro⟩, step158626⟩, step158627⟩, step158628⟩, True.intro⟩, step158629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46008 : Forces 13 101 9 [3,1,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step94364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94365⟩, True.intro⟩, step94366⟩, step94367⟩, step94368⟩, True.intro⟩, step94369⟩, step94370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20240 : Forces 13 101 8 [3,1,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46008
  decide +kernel

end Pure13L101
