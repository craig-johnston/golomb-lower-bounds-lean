import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23187 : Forces 13 101 9 [1,2,0,5,0,0,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step23188 : Forces 13 101 9 [1,2,8,5,0,0,0,7,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step51786 : Forces 13 101 10 [1,2,0,5,8,0,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step51787 : Forces 13 101 10 [1,2,9,5,8,0,0,7,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step51788 : Forces 13 101 10 [1,2,0,5,8,9,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step168760 : Forces 13 101 12 [1,2,0,5,8,0,9,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168761 : Forces 13 101 12 [1,2,11,5,8,0,9,7,0,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step168762 : Forces 13 101 12 [1,2,0,5,8,11,9,7,0,0,6,4] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step168763 : Forces 13 101 12 [1,2,0,5,8,0,9,7,11,0,6,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831441882c518828c2),(370,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step256216 : Forces 13 101 13 [1,2,0,5,8,0,9,7,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256217 : Forces 13 101 13 [1,2,12,5,8,0,9,7,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256218 : Forces 13 101 13 [1,2,0,5,8,12,9,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step256219 : Forces 13 101 13 [1,2,0,5,8,0,9,7,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168764 : Forces 13 101 12 [1,2,0,5,8,0,9,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step256216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256217⟩, True.intro⟩, True.intro⟩, step256218⟩, True.intro⟩, True.intro⟩, step256219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102814 : Forces 13 101 11 [1,2,0,5,8,0,9,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step168760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168761⟩, True.intro⟩, True.intro⟩, step168762⟩, True.intro⟩, True.intro⟩, step168763⟩, step168764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51789 : Forces 13 101 10 [1,2,0,5,8,0,9,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102814
  decide +kernel

theorem step51790 : Forces 13 101 10 [1,2,0,5,8,0,0,7,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168765 : Forces 13 101 12 [1,2,0,5,8,0,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step168766 : Forces 13 101 12 [1,2,11,5,8,0,0,7,0,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step168767 : Forces 13 101 12 [1,2,0,5,8,11,0,7,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step256220 : Forces 13 101 13 [1,2,0,5,8,0,11,7,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256221 : Forces 13 101 13 [1,2,12,5,8,0,11,7,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step404521 : Forces 13 101 15 [1,2,0,5,8,12,11,7,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404522 : Forces 13 101 15 [1,2,14,5,8,12,11,7,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step404523 : Forces 13 101 15 [1,2,0,5,8,12,11,7,14,9,6,4] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step350296 : Forces 13 101 14 [1,2,0,5,8,12,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step404521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404522⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404523⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256222 : Forces 13 101 13 [1,2,0,5,8,12,11,7,0,9,6,4] [] Required := by
  refine advance 3 5 ?_ step350296
  decide +kernel

theorem step256223 : Forces 13 101 13 [1,2,0,5,8,0,11,7,12,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step168768 : Forces 13 101 12 [1,2,0,5,8,0,11,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step256220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256221⟩, True.intro⟩, True.intro⟩, step256222⟩, True.intro⟩, True.intro⟩, step256223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168769 : Forces 13 101 12 [1,2,0,5,8,0,0,7,11,9,6,4] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step102815 : Forces 13 101 11 [1,2,0,5,8,0,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step168765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168766⟩, True.intro⟩, True.intro⟩, step168767⟩, step168768⟩, True.intro⟩, step168769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51791 : Forces 13 101 10 [1,2,0,5,8,0,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step102815
  decide +kernel

theorem step23189 : Forces 13 101 9 [1,2,0,5,8,0,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step51786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51787⟩, True.intro⟩, True.intro⟩, step51788⟩, step51789⟩, True.intro⟩, step51790⟩, step51791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51792 : Forces 13 101 10 [1,2,0,5,0,8,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step51793 : Forces 13 101 10 [1,2,9,5,0,8,0,7,0,0,6,4] [] Required := by
  refine priced 9999 [(251,p 0x1964c4a0a92731118a40c51862882942),(171,p 0x1964c4a0992731118a40c51862882942),(251,p 0x1964a4a0990730f14a40a51852882942),(164,p 0xcb24a504c839878a520528c2944),(178,p 0x32a92941320e61e2948),(105,p 0x32a92941120e61a2948),(171,p 0xcaa4a50448398314a),(181,p 0xcaa4a50447398314a),(101,p 0xca64a50447398314a),(4,p 0x324a52447398314a),(177,p 0x2e4a52447398314a),(321,p 0x12948739c294a)] ?_
  decide +kernel

theorem step51794 : Forces 13 101 10 [1,2,0,5,9,8,0,7,0,0,6,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step168770 : Forces 13 101 12 [1,2,0,5,0,8,9,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168771 : Forces 13 101 12 [1,2,11,5,0,8,9,7,0,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step168772 : Forces 13 101 12 [1,2,0,5,11,8,9,7,0,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step256224 : Forces 13 101 13 [1,2,0,5,0,8,9,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256225 : Forces 13 101 13 [1,2,12,5,0,8,9,7,11,0,6,4] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step256226 : Forces 13 101 13 [1,2,0,5,12,8,9,7,11,0,6,4] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step256227 : Forces 13 101 13 [1,2,0,5,0,8,9,7,11,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step168773 : Forces 13 101 12 [1,2,0,5,0,8,9,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step256224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256225⟩, True.intro⟩, step256226⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168774 : Forces 13 101 12 [1,2,0,5,0,8,9,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102816 : Forces 13 101 11 [1,2,0,5,0,8,9,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step168770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168771⟩, True.intro⟩, step168772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168773⟩, step168774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51795 : Forces 13 101 10 [1,2,0,5,0,8,9,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102816
  decide +kernel

theorem step168775 : Forces 13 101 12 [1,2,0,5,0,8,0,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168776 : Forces 13 101 12 [1,2,11,5,0,8,0,7,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step168777 : Forces 13 101 12 [1,2,0,5,11,8,0,7,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step256228 : Forces 13 101 13 [1,2,0,5,0,8,11,7,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256229 : Forces 13 101 13 [1,2,12,5,0,8,11,7,9,0,6,4] [] Required := by
  refine collision 1 4 5 7 19 ?_
  decide +kernel

theorem step350297 : Forces 13 101 14 [1,2,0,5,12,8,11,7,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350298 : Forces 13 101 14 [1,2,13,5,12,8,11,7,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350299 : Forces 13 101 14 [1,2,0,5,12,8,11,7,9,13,6,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step256230 : Forces 13 101 13 [1,2,0,5,12,8,11,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step350297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256231 : Forces 13 101 13 [1,2,0,5,0,8,11,7,9,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step168778 : Forces 13 101 12 [1,2,0,5,0,8,11,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step256228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256229⟩, True.intro⟩, step256230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256232 : Forces 13 101 13 [1,2,0,5,0,8,0,7,9,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step256233 : Forces 13 101 13 [1,2,12,5,0,8,0,7,9,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256234 : Forces 13 101 13 [1,2,0,5,12,8,0,7,9,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256235 : Forces 13 101 13 [1,2,0,5,0,8,12,7,9,11,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step168779 : Forces 13 101 12 [1,2,0,5,0,8,0,7,9,11,6,4] [] Required := by
  refine splitGap ?_ step256232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256233⟩, True.intro⟩, step256234⟩, True.intro⟩, step256235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102817 : Forces 13 101 11 [1,2,0,5,0,8,0,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step168775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168776⟩, True.intro⟩, step168777⟩, True.intro⟩, step168778⟩, True.intro⟩, True.intro⟩, step168779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51796 : Forces 13 101 10 [1,2,0,5,0,8,0,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102817
  decide +kernel

theorem step168780 : Forces 13 101 12 [1,2,0,5,0,8,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168781 : Forces 13 101 12 [1,2,11,5,0,8,0,7,0,9,6,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step168782 : Forces 13 101 12 [1,2,0,5,11,8,0,7,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step168783 : Forces 13 101 12 [1,2,0,5,0,8,11,7,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step256236 : Forces 13 101 13 [1,2,0,5,0,8,0,7,11,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step256237 : Forces 13 101 13 [1,2,12,5,0,8,0,7,11,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step256238 : Forces 13 101 13 [1,2,0,5,12,8,0,7,11,9,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step256239 : Forces 13 101 13 [1,2,0,5,0,8,12,7,11,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step168784 : Forces 13 101 12 [1,2,0,5,0,8,0,7,11,9,6,4] [] Required := by
  refine splitGap ?_ step256236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256237⟩, True.intro⟩, step256238⟩, True.intro⟩, step256239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102818 : Forces 13 101 11 [1,2,0,5,0,8,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step168780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168781⟩, True.intro⟩, step168782⟩, True.intro⟩, step168783⟩, True.intro⟩, step168784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51797 : Forces 13 101 10 [1,2,0,5,0,8,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step102818
  decide +kernel

theorem step23190 : Forces 13 101 9 [1,2,0,5,0,8,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step51792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51793⟩, True.intro⟩, step51794⟩, True.intro⟩, step51795⟩, True.intro⟩, step51796⟩, step51797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51798 : Forces 13 101 10 [1,2,0,5,0,0,8,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step51799 : Forces 13 101 10 [1,2,9,5,0,0,8,7,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x5494a4318c)] ?_
  decide +kernel

theorem step168785 : Forces 13 101 12 [1,2,0,5,9,0,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168786 : Forces 13 101 12 [1,2,11,5,9,0,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step256240 : Forces 13 101 13 [1,2,0,5,9,11,8,7,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256241 : Forces 13 101 13 [1,2,12,5,9,11,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256242 : Forces 13 101 13 [1,2,0,5,9,11,8,7,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step350300 : Forces 13 101 14 [1,2,0,5,9,11,8,7,0,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350301 : Forces 13 101 14 [1,2,13,5,9,11,8,7,0,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350302 : Forces 13 101 14 [1,2,0,5,9,11,8,7,13,12,6,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step256243 : Forces 13 101 13 [1,2,0,5,9,11,8,7,0,12,6,4] [] Required := by
  refine splitGap ?_ step350300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168787 : Forces 13 101 12 [1,2,0,5,9,11,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step256240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256242⟩, step256243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168788 : Forces 13 101 12 [1,2,0,5,9,0,8,7,11,0,6,4] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520528e4c831441882c518828c2),(370,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step256244 : Forces 13 101 13 [1,2,0,5,9,0,8,7,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256245 : Forces 13 101 13 [1,2,12,5,9,0,8,7,0,11,6,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step256246 : Forces 13 101 13 [1,2,0,5,9,12,8,7,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step256247 : Forces 13 101 13 [1,2,0,5,9,0,8,7,12,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168789 : Forces 13 101 12 [1,2,0,5,9,0,8,7,0,11,6,4] [] Required := by
  refine splitGap ?_ step256244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256245⟩, True.intro⟩, True.intro⟩, step256246⟩, True.intro⟩, True.intro⟩, step256247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102819 : Forces 13 101 11 [1,2,0,5,9,0,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step168785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168786⟩, True.intro⟩, True.intro⟩, step168787⟩, True.intro⟩, True.intro⟩, step168788⟩, step168789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51800 : Forces 13 101 10 [1,2,0,5,9,0,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102819
  decide +kernel

theorem step168790 : Forces 13 101 12 [1,2,0,5,0,9,8,7,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step168791 : Forces 13 101 12 [1,2,11,5,0,9,8,7,0,0,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(1667,p 0x94a4314a),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step256248 : Forces 13 101 13 [1,2,0,5,11,9,8,7,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step256249 : Forces 13 101 13 [1,2,12,5,11,9,8,7,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256250 : Forces 13 101 13 [1,2,0,5,11,9,8,7,12,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step350303 : Forces 13 101 14 [1,2,0,5,11,9,8,7,0,12,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350304 : Forces 13 101 14 [1,2,13,5,11,9,8,7,0,12,6,4] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step350305 : Forces 13 101 14 [1,2,0,5,11,9,8,7,13,12,6,4] [] Required := by
  refine collision 4 8 8 12 35 ?_
  decide +kernel

theorem step256251 : Forces 13 101 13 [1,2,0,5,11,9,8,7,0,12,6,4] [] Required := by
  refine splitGap ?_ step350303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168792 : Forces 13 101 12 [1,2,0,5,11,9,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step256248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256250⟩, step256251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256252 : Forces 13 101 13 [1,2,0,5,0,9,8,7,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256253 : Forces 13 101 13 [1,2,12,5,0,9,8,7,11,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step256254 : Forces 13 101 13 [1,2,0,5,12,9,8,7,11,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256255 : Forces 13 101 13 [1,2,0,5,0,9,8,7,11,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step168793 : Forces 13 101 12 [1,2,0,5,0,9,8,7,11,0,6,4] [] Required := by
  refine splitGap ?_ step256252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256253⟩, True.intro⟩, step256254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168794 : Forces 13 101 12 [1,2,0,5,0,9,8,7,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step102820 : Forces 13 101 11 [1,2,0,5,0,9,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step168790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168791⟩, True.intro⟩, step168792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168793⟩, step168794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51801 : Forces 13 101 10 [1,2,0,5,0,9,8,7,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102820
  decide +kernel

theorem step168795 : Forces 13 101 12 [1,2,0,5,0,0,8,7,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168796 : Forces 13 101 12 [1,2,11,5,0,0,8,7,9,0,6,4] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step168797 : Forces 13 101 12 [1,2,0,5,11,0,8,7,9,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step256256 : Forces 13 101 13 [1,2,0,5,0,11,8,7,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256257 : Forces 13 101 13 [1,2,12,5,0,11,8,7,9,0,6,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step350306 : Forces 13 101 14 [1,2,0,5,12,11,8,7,9,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350307 : Forces 13 101 14 [1,2,13,5,12,11,8,7,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step350308 : Forces 13 101 14 [1,2,0,5,12,11,8,7,9,13,6,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step256258 : Forces 13 101 13 [1,2,0,5,12,11,8,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step350306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256259 : Forces 13 101 13 [1,2,0,5,0,11,8,7,9,12,6,4] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step168798 : Forces 13 101 12 [1,2,0,5,0,11,8,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step256256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256257⟩, True.intro⟩, step256258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168799 : Forces 13 101 12 [1,2,0,5,0,0,8,7,9,11,6,4] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step102821 : Forces 13 101 11 [1,2,0,5,0,0,8,7,9,0,6,4] [] Required := by
  refine splitGap ?_ step168795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168796⟩, True.intro⟩, step168797⟩, step168798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51802 : Forces 13 101 10 [1,2,0,5,0,0,8,7,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102821
  decide +kernel

theorem step51803 : Forces 13 101 10 [1,2,0,5,0,0,8,7,0,9,6,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step23191 : Forces 13 101 9 [1,2,0,5,0,0,8,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step51798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51799⟩, True.intro⟩, step51800⟩, step51801⟩, True.intro⟩, True.intro⟩, step51802⟩, step51803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51804 : Forces 13 101 10 [1,2,0,5,0,0,0,7,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step51805 : Forces 13 101 10 [1,2,9,5,0,0,0,7,8,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step51806 : Forces 13 101 10 [1,2,0,5,9,0,0,7,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step168800 : Forces 13 101 12 [1,2,0,5,0,9,0,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168801 : Forces 13 101 12 [1,2,11,5,0,9,0,7,8,0,6,4] [] Required := by
  refine priced 10001 [(833,p 0xc98a48a520992730f18a40a51852882942),(834,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step256260 : Forces 13 101 13 [1,2,0,5,11,9,0,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step256261 : Forces 13 101 13 [1,2,12,5,11,9,0,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256262 : Forces 13 101 13 [1,2,0,5,11,9,12,7,8,0,6,4] [] Required := by
  refine priced 21 [(1,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step256263 : Forces 13 101 13 [1,2,0,5,11,9,0,7,8,12,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step168802 : Forces 13 101 12 [1,2,0,5,11,9,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step256260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256262⟩, True.intro⟩, True.intro⟩, step256263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256264 : Forces 13 101 13 [1,2,0,5,0,9,11,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256265 : Forces 13 101 13 [1,2,12,5,0,9,11,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256266 : Forces 13 101 13 [1,2,0,5,12,9,11,7,8,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step256267 : Forces 13 101 13 [1,2,0,5,0,9,11,7,8,12,6,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step168803 : Forces 13 101 12 [1,2,0,5,0,9,11,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step256264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256265⟩, True.intro⟩, step256266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168804 : Forces 13 101 12 [1,2,0,5,0,9,0,7,8,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step102822 : Forces 13 101 11 [1,2,0,5,0,9,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step168800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168801⟩, True.intro⟩, step168802⟩, True.intro⟩, step168803⟩, True.intro⟩, True.intro⟩, step168804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51807 : Forces 13 101 10 [1,2,0,5,0,9,0,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102822
  decide +kernel

theorem step168805 : Forces 13 101 12 [1,2,0,5,0,0,9,7,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step168806 : Forces 13 101 12 [1,2,11,5,0,0,9,7,8,0,6,4] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step168807 : Forces 13 101 12 [1,2,0,5,11,0,9,7,8,0,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step256268 : Forces 13 101 13 [1,2,0,5,0,11,9,7,8,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step256269 : Forces 13 101 13 [1,2,12,5,0,11,9,7,8,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step350309 : Forces 13 101 14 [1,2,0,5,12,11,9,7,8,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350310 : Forces 13 101 14 [1,2,13,5,12,11,9,7,8,0,6,4] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step350311 : Forces 13 101 14 [1,2,0,5,12,11,9,7,8,13,6,4] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step256270 : Forces 13 101 13 [1,2,0,5,12,11,9,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step350309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256271 : Forces 13 101 13 [1,2,0,5,0,11,9,7,8,12,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step168808 : Forces 13 101 12 [1,2,0,5,0,11,9,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step256268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256269⟩, True.intro⟩, step256270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168809 : Forces 13 101 12 [1,2,0,5,0,0,9,7,8,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step102823 : Forces 13 101 11 [1,2,0,5,0,0,9,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step168805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168806⟩, True.intro⟩, step168807⟩, step168808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51808 : Forces 13 101 10 [1,2,0,5,0,0,9,7,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step102823
  decide +kernel

theorem step51809 : Forces 13 101 10 [1,2,0,5,0,0,0,7,8,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23192 : Forces 13 101 9 [1,2,0,5,0,0,0,7,8,0,6,4] [] Required := by
  refine splitGap ?_ step51804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51805⟩, True.intro⟩, step51806⟩, step51807⟩, step51808⟩, True.intro⟩, True.intro⟩, step51809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51810 : Forces 13 101 10 [1,2,0,5,0,0,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step51811 : Forces 13 101 10 [1,2,9,5,0,0,0,7,0,8,6,4] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step51812 : Forces 13 101 10 [1,2,0,5,9,0,0,7,0,8,6,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step168810 : Forces 13 101 12 [1,2,0,5,0,9,0,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step168811 : Forces 13 101 12 [1,2,11,5,0,9,0,7,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step256272 : Forces 13 101 13 [1,2,0,5,11,9,0,7,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step256273 : Forces 13 101 13 [1,2,12,5,11,9,0,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350312 : Forces 13 101 14 [1,2,0,5,11,9,12,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350313 : Forces 13 101 14 [1,2,13,5,11,9,12,7,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350314 : Forces 13 101 14 [1,2,0,5,11,9,12,7,13,8,6,4] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step256274 : Forces 13 101 13 [1,2,0,5,11,9,12,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step350312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256275 : Forces 13 101 13 [1,2,0,5,11,9,0,7,12,8,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step168812 : Forces 13 101 12 [1,2,0,5,11,9,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step256272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256274⟩, True.intro⟩, step256275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168813 : Forces 13 101 12 [1,2,0,5,0,9,11,7,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step168814 : Forces 13 101 12 [1,2,0,5,0,9,0,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step102824 : Forces 13 101 11 [1,2,0,5,0,9,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step168810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168811⟩, True.intro⟩, step168812⟩, True.intro⟩, step168813⟩, True.intro⟩, step168814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51813 : Forces 13 101 10 [1,2,0,5,0,9,0,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102824
  decide +kernel

theorem step168815 : Forces 13 101 12 [1,2,0,5,0,0,9,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step168816 : Forces 13 101 12 [1,2,11,5,0,0,9,7,0,8,6,4] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step168817 : Forces 13 101 12 [1,2,0,5,11,0,9,7,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step256276 : Forces 13 101 13 [1,2,0,5,0,11,9,7,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step256277 : Forces 13 101 13 [1,2,12,5,0,11,9,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step350315 : Forces 13 101 14 [1,2,0,5,12,11,9,7,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350316 : Forces 13 101 14 [1,2,13,5,12,11,9,7,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step350317 : Forces 13 101 14 [1,2,0,5,12,11,9,7,13,8,6,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step256278 : Forces 13 101 13 [1,2,0,5,12,11,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step350315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256279 : Forces 13 101 13 [1,2,0,5,0,11,9,7,12,8,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step168818 : Forces 13 101 12 [1,2,0,5,0,11,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step256276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256277⟩, True.intro⟩, step256278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168819 : Forces 13 101 12 [1,2,0,5,0,0,9,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step102825 : Forces 13 101 11 [1,2,0,5,0,0,9,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step168815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168816⟩, True.intro⟩, step168817⟩, step168818⟩, True.intro⟩, True.intro⟩, step168819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51814 : Forces 13 101 10 [1,2,0,5,0,0,9,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step102825
  decide +kernel

theorem step51815 : Forces 13 101 10 [1,2,0,5,0,0,0,7,9,8,6,4] [] Required := by
  refine priced 10002 [(471,p 0x2e9a2414834518828c2),(117,p 0x2689e39482c518820c2),(118,p 0x2689e39482c418820c2),(118,p 0x2689e314824418820c2),(117,p 0x2289e314824418820c2),(353,p 0x2289a314824418820c2)] ?_
  decide +kernel

theorem step23193 : Forces 13 101 9 [1,2,0,5,0,0,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step51810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51811⟩, True.intro⟩, step51812⟩, step51813⟩, step51814⟩, True.intro⟩, step51815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10722 : Forces 13 101 8 [1,2,0,5,0,0,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step23187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23188⟩, True.intro⟩, step23189⟩, step23190⟩, step23191⟩, True.intro⟩, step23192⟩, step23193⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
