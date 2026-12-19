import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62733 : Forces 13 101 10 [1,3,0,6,8,0,0,0,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step62734 : Forces 13 101 10 [1,3,9,6,8,0,0,0,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step115852 : Forces 13 101 11 [1,3,0,6,8,9,0,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step115853 : Forces 13 101 11 [1,3,10,6,8,9,0,0,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184138 : Forces 13 101 12 [1,3,0,6,8,9,10,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184139 : Forces 13 101 12 [1,3,11,6,8,9,10,0,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step271815 : Forces 13 101 13 [1,3,0,6,8,9,10,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271816 : Forces 13 101 13 [1,3,12,6,8,9,10,11,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step271817 : Forces 13 101 13 [1,3,0,6,8,9,10,11,12,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step271818 : Forces 13 101 13 [1,3,0,6,8,9,10,11,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184140 : Forces 13 101 12 [1,3,0,6,8,9,10,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step271815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271817⟩, step271818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271819 : Forces 13 101 13 [1,3,0,6,8,9,10,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271820 : Forces 13 101 13 [1,3,12,6,8,9,10,0,11,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step271821 : Forces 13 101 13 [1,3,0,6,8,9,10,12,11,0,2,5] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step271822 : Forces 13 101 13 [1,3,0,6,8,9,10,0,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184141 : Forces 13 101 12 [1,3,0,6,8,9,10,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step271819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271821⟩, True.intro⟩, step271822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271823 : Forces 13 101 13 [1,3,0,6,8,9,10,0,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step271824 : Forces 13 101 13 [1,3,12,6,8,9,10,0,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step434519 : Forces 13 101 16 [1,3,0,6,8,9,10,12,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434520 : Forces 13 101 16 [1,3,15,6,8,9,10,12,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434521 : Forces 13 101 16 [1,3,0,6,8,9,10,12,15,11,2,5] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step409359 : Forces 13 101 15 [1,3,0,6,8,9,10,12,0,11,2,5] [] Required := by
  refine splitGap ?_ step434519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359565 : Forces 13 101 14 [1,3,0,6,8,9,10,12,0,11,2,5] [] Required := by
  refine advance 3 5 ?_ step409359
  decide +kernel

theorem step271825 : Forces 13 101 13 [1,3,0,6,8,9,10,12,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359565
  decide +kernel

theorem step271826 : Forces 13 101 13 [1,3,0,6,8,9,10,0,12,11,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184142 : Forces 13 101 12 [1,3,0,6,8,9,10,0,0,11,2,5] [] Required := by
  refine splitGap ?_ step271823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271825⟩, step271826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115854 : Forces 13 101 11 [1,3,0,6,8,9,10,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184140⟩, step184141⟩, step184142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184143 : Forces 13 101 12 [1,3,0,6,8,9,0,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184144 : Forces 13 101 12 [1,3,11,6,8,9,0,10,0,0,2,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step271827 : Forces 13 101 13 [1,3,0,6,8,9,11,10,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271828 : Forces 13 101 13 [1,3,12,6,8,9,11,10,0,0,2,5] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step359566 : Forces 13 101 14 [1,3,0,6,8,9,11,10,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359567 : Forces 13 101 14 [1,3,13,6,8,9,11,10,12,0,2,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step359568 : Forces 13 101 14 [1,3,0,6,8,9,11,10,12,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step271829 : Forces 13 101 13 [1,3,0,6,8,9,11,10,12,0,2,5] [] Required := by
  refine splitGap ?_ step359566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271830 : Forces 13 101 13 [1,3,0,6,8,9,11,10,0,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184145 : Forces 13 101 12 [1,3,0,6,8,9,11,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step271827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271829⟩, step271830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271831 : Forces 13 101 13 [1,3,0,6,8,9,0,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271832 : Forces 13 101 13 [1,3,12,6,8,9,0,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step271833 : Forces 13 101 13 [1,3,0,6,8,9,12,10,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step271834 : Forces 13 101 13 [1,3,0,6,8,9,0,10,11,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184146 : Forces 13 101 12 [1,3,0,6,8,9,0,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step271831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271833⟩, True.intro⟩, True.intro⟩, step271834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271835 : Forces 13 101 13 [1,3,0,6,8,9,0,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step271836 : Forces 13 101 13 [1,3,12,6,8,9,0,10,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step434522 : Forces 13 101 16 [1,3,0,6,8,9,12,10,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434523 : Forces 13 101 16 [1,3,15,6,8,9,12,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step445319 : Forces 13 101 17 [1,3,0,6,8,9,12,10,15,11,2,5] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445320 : Forces 13 101 17 [1,3,16,6,8,9,12,10,15,11,2,5] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step434524 : Forces 13 101 16 [1,3,0,6,8,9,12,10,15,11,2,5] [] Required := by
  refine splitGap ?_ step445319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409360 : Forces 13 101 15 [1,3,0,6,8,9,12,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step434522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359569 : Forces 13 101 14 [1,3,0,6,8,9,12,10,0,11,2,5] [] Required := by
  refine advance 3 5 ?_ step409360
  decide +kernel

theorem step271837 : Forces 13 101 13 [1,3,0,6,8,9,12,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359569
  decide +kernel

theorem step271838 : Forces 13 101 13 [1,3,0,6,8,9,0,10,12,11,2,5] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step184147 : Forces 13 101 12 [1,3,0,6,8,9,0,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step271835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271837⟩, True.intro⟩, step271838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115855 : Forces 13 101 11 [1,3,0,6,8,9,0,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184145⟩, True.intro⟩, step184146⟩, step184147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184148 : Forces 13 101 12 [1,3,0,6,8,9,0,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184149 : Forces 13 101 12 [1,3,11,6,8,9,0,0,10,0,2,5] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step271839 : Forces 13 101 13 [1,3,0,6,8,9,11,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271840 : Forces 13 101 13 [1,3,12,6,8,9,11,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step271841 : Forces 13 101 13 [1,3,0,6,8,9,11,12,10,0,2,5] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step271842 : Forces 13 101 13 [1,3,0,6,8,9,11,0,10,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184150 : Forces 13 101 12 [1,3,0,6,8,9,11,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step271839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271841⟩, True.intro⟩, step271842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271843 : Forces 13 101 13 [1,3,0,6,8,9,0,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271844 : Forces 13 101 13 [1,3,12,6,8,9,0,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step271845 : Forces 13 101 13 [1,3,0,6,8,9,12,11,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step271846 : Forces 13 101 13 [1,3,0,6,8,9,0,11,10,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184151 : Forces 13 101 12 [1,3,0,6,8,9,0,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step271843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271845⟩, True.intro⟩, True.intro⟩, step271846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184152 : Forces 13 101 12 [1,3,0,6,8,9,0,0,10,11,2,5] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step115856 : Forces 13 101 11 [1,3,0,6,8,9,0,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184150⟩, step184151⟩, True.intro⟩, step184152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115857 : Forces 13 101 11 [1,3,0,6,8,9,0,0,0,10,2,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step62735 : Forces 13 101 10 [1,3,0,6,8,9,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115854⟩, step115855⟩, step115856⟩, step115857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115858 : Forces 13 101 11 [1,3,0,6,8,0,9,0,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115859 : Forces 13 101 11 [1,3,10,6,8,0,9,0,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184153 : Forces 13 101 12 [1,3,0,6,8,10,9,0,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step184154 : Forces 13 101 12 [1,3,11,6,8,10,9,0,0,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step271847 : Forces 13 101 13 [1,3,0,6,8,10,9,11,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271848 : Forces 13 101 13 [1,3,12,6,8,10,9,11,0,0,2,5] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step359570 : Forces 13 101 14 [1,3,0,6,8,10,9,11,12,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359571 : Forces 13 101 14 [1,3,13,6,8,10,9,11,12,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step359572 : Forces 13 101 14 [1,3,0,6,8,10,9,11,12,13,2,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step271849 : Forces 13 101 13 [1,3,0,6,8,10,9,11,12,0,2,5] [] Required := by
  refine splitGap ?_ step359570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271850 : Forces 13 101 13 [1,3,0,6,8,10,9,11,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184155 : Forces 13 101 12 [1,3,0,6,8,10,9,11,0,0,2,5] [] Required := by
  refine splitGap ?_ step271847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271849⟩, step271850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271851 : Forces 13 101 13 [1,3,0,6,8,10,9,0,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271852 : Forces 13 101 13 [1,3,12,6,8,10,9,0,11,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step359573 : Forces 13 101 14 [1,3,0,6,8,10,9,12,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359574 : Forces 13 101 14 [1,3,13,6,8,10,9,12,11,0,2,5] [] Required := by
  refine collision 0 4 7 9 23 ?_
  decide +kernel

theorem step359575 : Forces 13 101 14 [1,3,0,6,8,10,9,12,11,13,2,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step271853 : Forces 13 101 13 [1,3,0,6,8,10,9,12,11,0,2,5] [] Required := by
  refine splitGap ?_ step359573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271854 : Forces 13 101 13 [1,3,0,6,8,10,9,0,11,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step184156 : Forces 13 101 12 [1,3,0,6,8,10,9,0,11,0,2,5] [] Required := by
  refine splitGap ?_ step271851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271853⟩, True.intro⟩, step271854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184157 : Forces 13 101 12 [1,3,0,6,8,10,9,0,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step115860 : Forces 13 101 11 [1,3,0,6,8,10,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step184153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184155⟩, step184156⟩, step184157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184158 : Forces 13 101 12 [1,3,0,6,8,0,9,10,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184159 : Forces 13 101 12 [1,3,11,6,8,0,9,10,0,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step184160 : Forces 13 101 12 [1,3,0,6,8,11,9,10,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271855 : Forces 13 101 13 [1,3,0,6,8,0,9,10,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step271856 : Forces 13 101 13 [1,3,12,6,8,0,9,10,11,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step271857 : Forces 13 101 13 [1,3,0,6,8,12,9,10,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step271858 : Forces 13 101 13 [1,3,0,6,8,0,9,10,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184161 : Forces 13 101 12 [1,3,0,6,8,0,9,10,11,0,2,5] [] Required := by
  refine splitGap ?_ step271855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271856⟩, True.intro⟩, True.intro⟩, step271857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271859 : Forces 13 101 13 [1,3,0,6,8,0,9,10,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271860 : Forces 13 101 13 [1,3,12,6,8,0,9,10,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step434525 : Forces 13 101 16 [1,3,0,6,8,12,9,10,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434526 : Forces 13 101 16 [1,3,15,6,8,12,9,10,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434527 : Forces 13 101 16 [1,3,0,6,8,12,9,10,15,11,2,5] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step409361 : Forces 13 101 15 [1,3,0,6,8,12,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step434525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359576 : Forces 13 101 14 [1,3,0,6,8,12,9,10,0,11,2,5] [] Required := by
  refine advance 3 5 ?_ step409361
  decide +kernel

theorem step271861 : Forces 13 101 13 [1,3,0,6,8,12,9,10,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359576
  decide +kernel

theorem step271862 : Forces 13 101 13 [1,3,0,6,8,0,9,10,12,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step184162 : Forces 13 101 12 [1,3,0,6,8,0,9,10,0,11,2,5] [] Required := by
  refine splitGap ?_ step271859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271860⟩, True.intro⟩, True.intro⟩, step271861⟩, True.intro⟩, True.intro⟩, step271862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115861 : Forces 13 101 11 [1,3,0,6,8,0,9,10,0,0,2,5] [] Required := by
  refine splitGap ?_ step184158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184159⟩, True.intro⟩, True.intro⟩, step184160⟩, True.intro⟩, True.intro⟩, step184161⟩, step184162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184163 : Forces 13 101 12 [1,3,0,6,8,0,9,0,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184164 : Forces 13 101 12 [1,3,11,6,8,0,9,0,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step271863 : Forces 13 101 13 [1,3,0,6,8,11,9,0,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271864 : Forces 13 101 13 [1,3,12,6,8,11,9,0,10,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step359577 : Forces 13 101 14 [1,3,0,6,8,11,9,12,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359578 : Forces 13 101 14 [1,3,13,6,8,11,9,12,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step359579 : Forces 13 101 14 [1,3,0,6,8,11,9,12,10,13,2,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step271865 : Forces 13 101 13 [1,3,0,6,8,11,9,12,10,0,2,5] [] Required := by
  refine splitGap ?_ step359577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271866 : Forces 13 101 13 [1,3,0,6,8,11,9,0,10,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step184165 : Forces 13 101 12 [1,3,0,6,8,11,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step271863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271865⟩, True.intro⟩, step271866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271867 : Forces 13 101 13 [1,3,0,6,8,0,9,11,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step271868 : Forces 13 101 13 [1,3,12,6,8,0,9,11,10,0,2,5] [] Required := by
  refine collision 1 4 7 9 21 ?_
  decide +kernel

theorem step271869 : Forces 13 101 13 [1,3,0,6,8,12,9,11,10,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step271870 : Forces 13 101 13 [1,3,0,6,8,0,9,11,10,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184166 : Forces 13 101 12 [1,3,0,6,8,0,9,11,10,0,2,5] [] Required := by
  refine splitGap ?_ step271867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271868⟩, True.intro⟩, True.intro⟩, step271869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184167 : Forces 13 101 12 [1,3,0,6,8,0,9,0,10,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step115862 : Forces 13 101 11 [1,3,0,6,8,0,9,0,10,0,2,5] [] Required := by
  refine splitGap ?_ step184163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184164⟩, True.intro⟩, True.intro⟩, step184165⟩, True.intro⟩, step184166⟩, True.intro⟩, step184167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115863 : Forces 13 101 11 [1,3,0,6,8,0,9,0,0,10,2,5] [] Required := by
  refine priced 9 [(1,p 0xcae4a0e44731439882c518828c2),(1,p 0x4c8420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step62736 : Forces 13 101 10 [1,3,0,6,8,0,9,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step115858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115859⟩, True.intro⟩, True.intro⟩, step115860⟩, True.intro⟩, step115861⟩, step115862⟩, step115863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115864 : Forces 13 101 11 [1,3,0,6,8,0,0,9,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step115865 : Forces 13 101 11 [1,3,10,6,8,0,0,9,0,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184168 : Forces 13 101 12 [1,3,0,6,8,10,0,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step184169 : Forces 13 101 12 [1,3,11,6,8,10,0,9,0,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step271871 : Forces 13 101 13 [1,3,0,6,8,10,11,9,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step271872 : Forces 13 101 13 [1,3,12,6,8,10,11,9,0,0,2,5] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step271873 : Forces 13 101 13 [1,3,0,6,8,10,11,9,12,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step271874 : Forces 13 101 13 [1,3,0,6,8,10,11,9,0,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184170 : Forces 13 101 12 [1,3,0,6,8,10,11,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step271871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271873⟩, step271874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271875 : Forces 13 101 13 [1,3,0,6,8,10,0,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271876 : Forces 13 101 13 [1,3,12,6,8,10,0,9,11,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step359580 : Forces 13 101 14 [1,3,0,6,8,10,12,9,11,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359581 : Forces 13 101 14 [1,3,13,6,8,10,12,9,11,0,2,5] [] Required := by
  refine collision 0 5 5 8 31 ?_
  decide +kernel

theorem step359582 : Forces 13 101 14 [1,3,0,6,8,10,12,9,11,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step271877 : Forces 13 101 13 [1,3,0,6,8,10,12,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step359580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271878 : Forces 13 101 13 [1,3,0,6,8,10,0,9,11,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184171 : Forces 13 101 12 [1,3,0,6,8,10,0,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step271875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271877⟩, True.intro⟩, True.intro⟩, step271878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184172 : Forces 13 101 12 [1,3,0,6,8,10,0,9,0,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step115866 : Forces 13 101 11 [1,3,0,6,8,10,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184170⟩, True.intro⟩, step184171⟩, step184172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184173 : Forces 13 101 12 [1,3,0,6,8,0,10,9,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step184174 : Forces 13 101 12 [1,3,11,6,8,0,10,9,0,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step184175 : Forces 13 101 12 [1,3,0,6,8,11,10,9,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step271879 : Forces 13 101 13 [1,3,0,6,8,0,10,9,11,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step271880 : Forces 13 101 13 [1,3,12,6,8,0,10,9,11,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step271881 : Forces 13 101 13 [1,3,0,6,8,12,10,9,11,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step271882 : Forces 13 101 13 [1,3,0,6,8,0,10,9,11,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step184176 : Forces 13 101 12 [1,3,0,6,8,0,10,9,11,0,2,5] [] Required := by
  refine splitGap ?_ step271879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271880⟩, True.intro⟩, True.intro⟩, step271881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271883 : Forces 13 101 13 [1,3,0,6,8,0,10,9,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step271884 : Forces 13 101 13 [1,3,12,6,8,0,10,9,0,11,2,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step434528 : Forces 13 101 16 [1,3,0,6,8,12,10,9,0,11,2,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434529 : Forces 13 101 16 [1,3,15,6,8,12,10,9,0,11,2,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step434530 : Forces 13 101 16 [1,3,0,6,8,12,10,9,15,11,2,5] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step409362 : Forces 13 101 15 [1,3,0,6,8,12,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step434528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359583 : Forces 13 101 14 [1,3,0,6,8,12,10,9,0,11,2,5] [] Required := by
  refine advance 3 5 ?_ step409362
  decide +kernel

theorem step271885 : Forces 13 101 13 [1,3,0,6,8,12,10,9,0,11,2,5] [] Required := by
  refine advance 9 11 ?_ step359583
  decide +kernel

theorem step271886 : Forces 13 101 13 [1,3,0,6,8,0,10,9,12,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step184177 : Forces 13 101 12 [1,3,0,6,8,0,10,9,0,11,2,5] [] Required := by
  refine splitGap ?_ step271883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271884⟩, True.intro⟩, True.intro⟩, step271885⟩, True.intro⟩, True.intro⟩, step271886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115867 : Forces 13 101 11 [1,3,0,6,8,0,10,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step184173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184174⟩, True.intro⟩, True.intro⟩, step184175⟩, True.intro⟩, True.intro⟩, step184176⟩, step184177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184178 : Forces 13 101 12 [1,3,0,6,8,0,0,9,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184179 : Forces 13 101 12 [1,3,11,6,8,0,0,9,10,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step184180 : Forces 13 101 12 [1,3,0,6,8,11,0,9,10,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step271887 : Forces 13 101 13 [1,3,0,6,8,0,11,9,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step271888 : Forces 13 101 13 [1,3,12,6,8,0,11,9,10,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step271889 : Forces 13 101 13 [1,3,0,6,8,12,11,9,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step271890 : Forces 13 101 13 [1,3,0,6,8,0,11,9,10,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184181 : Forces 13 101 12 [1,3,0,6,8,0,11,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step271887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271888⟩, True.intro⟩, True.intro⟩, step271889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184182 : Forces 13 101 12 [1,3,0,6,8,0,0,9,10,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step115868 : Forces 13 101 11 [1,3,0,6,8,0,0,9,10,0,2,5] [] Required := by
  refine splitGap ?_ step184178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184179⟩, True.intro⟩, True.intro⟩, step184180⟩, step184181⟩, True.intro⟩, True.intro⟩, step184182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115869 : Forces 13 101 11 [1,3,0,6,8,0,0,9,0,10,2,5] [] Required := by
  refine priced 9 [(1,p 0xc96941344731439882c518828c2),(1,p 0x25291e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step62737 : Forces 13 101 10 [1,3,0,6,8,0,0,9,0,0,2,5] [] Required := by
  refine splitGap ?_ step115864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115865⟩, True.intro⟩, True.intro⟩, step115866⟩, step115867⟩, True.intro⟩, step115868⟩, step115869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115870 : Forces 13 101 11 [1,3,0,6,8,0,0,0,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step115871 : Forces 13 101 11 [1,3,10,6,8,0,0,0,9,0,2,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step184183 : Forces 13 101 12 [1,3,0,6,8,10,0,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step184184 : Forces 13 101 12 [1,3,11,6,8,10,0,0,9,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step271891 : Forces 13 101 13 [1,3,0,6,8,10,11,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271892 : Forces 13 101 13 [1,3,12,6,8,10,11,0,9,0,2,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step271893 : Forces 13 101 13 [1,3,0,6,8,10,11,12,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step271894 : Forces 13 101 13 [1,3,0,6,8,10,11,0,9,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184185 : Forces 13 101 12 [1,3,0,6,8,10,11,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step271891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271893⟩, True.intro⟩, step271894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271895 : Forces 13 101 13 [1,3,0,6,8,10,0,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step271896 : Forces 13 101 13 [1,3,12,6,8,10,0,11,9,0,2,5] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step359584 : Forces 13 101 14 [1,3,0,6,8,10,12,11,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359585 : Forces 13 101 14 [1,3,13,6,8,10,12,11,9,0,2,5] [] Required := by
  refine collision 0 4 6 8 23 ?_
  decide +kernel

theorem step359586 : Forces 13 101 14 [1,3,0,6,8,10,12,11,9,13,2,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step271897 : Forces 13 101 13 [1,3,0,6,8,10,12,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step359584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271898 : Forces 13 101 13 [1,3,0,6,8,10,0,11,9,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184186 : Forces 13 101 12 [1,3,0,6,8,10,0,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step271895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271897⟩, True.intro⟩, True.intro⟩, step271898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184187 : Forces 13 101 12 [1,3,0,6,8,10,0,0,9,11,2,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step115872 : Forces 13 101 11 [1,3,0,6,8,10,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184185⟩, step184186⟩, True.intro⟩, step184187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184188 : Forces 13 101 12 [1,3,0,6,8,0,10,0,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step184189 : Forces 13 101 12 [1,3,11,6,8,0,10,0,9,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step271899 : Forces 13 101 13 [1,3,0,6,8,11,10,0,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step271900 : Forces 13 101 13 [1,3,12,6,8,11,10,0,9,0,2,5] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step271901 : Forces 13 101 13 [1,3,0,6,8,11,10,12,9,0,2,5] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step271902 : Forces 13 101 13 [1,3,0,6,8,11,10,0,9,12,2,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step184190 : Forces 13 101 12 [1,3,0,6,8,11,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step271899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271901⟩, True.intro⟩, step271902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271903 : Forces 13 101 13 [1,3,0,6,8,0,10,11,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step271904 : Forces 13 101 13 [1,3,12,6,8,0,10,11,9,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step271905 : Forces 13 101 13 [1,3,0,6,8,12,10,11,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step271906 : Forces 13 101 13 [1,3,0,6,8,0,10,11,9,12,2,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step184191 : Forces 13 101 12 [1,3,0,6,8,0,10,11,9,0,2,5] [] Required := by
  refine splitGap ?_ step271903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271904⟩, True.intro⟩, True.intro⟩, step271905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184192 : Forces 13 101 12 [1,3,0,6,8,0,10,0,9,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x2e4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step115873 : Forces 13 101 11 [1,3,0,6,8,0,10,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step184188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184189⟩, True.intro⟩, True.intro⟩, step184190⟩, True.intro⟩, step184191⟩, True.intro⟩, step184192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184193 : Forces 13 101 12 [1,3,0,6,8,0,0,10,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step184194 : Forces 13 101 12 [1,3,11,6,8,0,0,10,9,0,2,5] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step184195 : Forces 13 101 12 [1,3,0,6,8,11,0,10,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step271907 : Forces 13 101 13 [1,3,0,6,8,0,11,10,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step271908 : Forces 13 101 13 [1,3,12,6,8,0,11,10,9,0,2,5] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step359587 : Forces 13 101 14 [1,3,0,6,8,12,11,10,9,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step359588 : Forces 13 101 14 [1,3,13,6,8,12,11,10,9,0,2,5] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step359589 : Forces 13 101 14 [1,3,0,6,8,12,11,10,9,13,2,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step271909 : Forces 13 101 13 [1,3,0,6,8,12,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step359587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271910 : Forces 13 101 13 [1,3,0,6,8,0,11,10,9,12,2,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step184196 : Forces 13 101 12 [1,3,0,6,8,0,11,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step271907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step271908⟩, True.intro⟩, True.intro⟩, step271909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184197 : Forces 13 101 12 [1,3,0,6,8,0,0,10,9,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step115874 : Forces 13 101 11 [1,3,0,6,8,0,0,10,9,0,2,5] [] Required := by
  refine splitGap ?_ step184193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184194⟩, True.intro⟩, True.intro⟩, step184195⟩, step184196⟩, True.intro⟩, True.intro⟩, step184197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115875 : Forces 13 101 11 [1,3,0,6,8,0,0,0,9,10,2,5] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step62738 : Forces 13 101 10 [1,3,0,6,8,0,0,0,9,0,2,5] [] Required := by
  refine splitGap ?_ step115870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115871⟩, True.intro⟩, True.intro⟩, step115872⟩, step115873⟩, step115874⟩, True.intro⟩, step115875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62739 : Forces 13 101 10 [1,3,0,6,8,0,0,0,0,9,2,5] [] Required := by
  refine priced 9 [(1,p 0x195d344731439882c518828c2),(1,p 0x2689e318c),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step29494 : Forces 13 101 9 [1,3,0,6,8,0,0,0,0,0,2,5] [] Required := by
  refine splitGap ?_ step62733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62734⟩, True.intro⟩, True.intro⟩, step62735⟩, step62736⟩, step62737⟩, step62738⟩, step62739⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
