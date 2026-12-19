import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step95749 : Forces 13 101 10 [3,1,0,0,0,0,5,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step95750 : Forces 13 101 10 [3,1,9,0,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x84206962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step160348 : Forces 13 101 11 [3,1,0,9,0,0,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step160349 : Forces 13 101 11 [3,1,10,9,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step244836 : Forces 13 101 12 [3,1,0,9,10,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244837 : Forces 13 101 12 [3,1,11,9,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step340835 : Forces 13 101 13 [3,1,0,9,10,11,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340836 : Forces 13 101 13 [3,1,12,9,10,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340837 : Forces 13 101 13 [3,1,0,9,10,11,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step340838 : Forces 13 101 13 [3,1,0,9,10,11,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step244838 : Forces 13 101 12 [3,1,0,9,10,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step340835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340837⟩, True.intro⟩, step340838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340839 : Forces 13 101 13 [3,1,0,9,10,0,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340840 : Forces 13 101 13 [3,1,12,9,10,0,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399700 : Forces 13 101 14 [3,1,0,9,10,12,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399701 : Forces 13 101 14 [3,1,13,9,10,12,5,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step399702 : Forces 13 101 14 [3,1,0,9,10,12,5,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step340841 : Forces 13 101 13 [3,1,0,9,10,12,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step399700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340842 : Forces 13 101 13 [3,1,0,9,10,0,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244839 : Forces 13 101 12 [3,1,0,9,10,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step340839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340840⟩, True.intro⟩, True.intro⟩, step340841⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244840 : Forces 13 101 12 [3,1,0,9,10,0,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160350 : Forces 13 101 11 [3,1,0,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step244836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244837⟩, True.intro⟩, True.intro⟩, step244838⟩, True.intro⟩, step244839⟩, True.intro⟩, step244840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244841 : Forces 13 101 12 [3,1,0,9,0,10,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244842 : Forces 13 101 12 [3,1,11,9,0,10,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340843 : Forces 13 101 13 [3,1,0,9,11,10,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340844 : Forces 13 101 13 [3,1,12,9,11,10,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step399703 : Forces 13 101 14 [3,1,0,9,11,10,5,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399704 : Forces 13 101 14 [3,1,13,9,11,10,5,12,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step399705 : Forces 13 101 14 [3,1,0,9,11,10,5,12,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340845 : Forces 13 101 13 [3,1,0,9,11,10,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step399703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340846 : Forces 13 101 13 [3,1,0,9,11,10,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step244843 : Forces 13 101 12 [3,1,0,9,11,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step340843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340845⟩, True.intro⟩, step340846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340847 : Forces 13 101 13 [3,1,0,9,0,10,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340848 : Forces 13 101 13 [3,1,12,9,0,10,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399706 : Forces 13 101 14 [3,1,0,9,12,10,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399707 : Forces 13 101 14 [3,1,13,9,12,10,5,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step399708 : Forces 13 101 14 [3,1,0,9,12,10,5,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340849 : Forces 13 101 13 [3,1,0,9,12,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step399706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340850 : Forces 13 101 13 [3,1,0,9,0,10,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244844 : Forces 13 101 12 [3,1,0,9,0,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step340847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340848⟩, True.intro⟩, step340849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340851 : Forces 13 101 13 [3,1,0,9,0,10,5,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340852 : Forces 13 101 13 [3,1,12,9,0,10,5,0,7,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x44841c314a)] ?_
  decide +kernel

theorem step399709 : Forces 13 101 14 [3,1,0,9,12,10,5,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step399710 : Forces 13 101 14 [3,1,13,9,12,10,5,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399711 : Forces 13 101 14 [3,1,0,9,12,10,5,13,7,11,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step340853 : Forces 13 101 13 [3,1,0,9,12,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step399709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340854 : Forces 13 101 13 [3,1,0,9,0,10,5,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step244845 : Forces 13 101 12 [3,1,0,9,0,10,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step340851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340852⟩, True.intro⟩, step340853⟩, True.intro⟩, True.intro⟩, step340854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160351 : Forces 13 101 11 [3,1,0,9,0,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step244841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244842⟩, True.intro⟩, step244843⟩, True.intro⟩, True.intro⟩, step244844⟩, True.intro⟩, step244845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244846 : Forces 13 101 12 [3,1,0,9,0,0,5,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244847 : Forces 13 101 12 [3,1,11,9,0,0,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340855 : Forces 13 101 13 [3,1,0,9,11,0,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340856 : Forces 13 101 13 [3,1,12,9,11,0,5,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step340857 : Forces 13 101 13 [3,1,0,9,11,12,5,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step340858 : Forces 13 101 13 [3,1,0,9,11,0,5,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step244848 : Forces 13 101 12 [3,1,0,9,11,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step340855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340856⟩, True.intro⟩, True.intro⟩, step340857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340859 : Forces 13 101 13 [3,1,0,9,0,11,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340860 : Forces 13 101 13 [3,1,12,9,0,11,5,10,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step399712 : Forces 13 101 14 [3,1,0,9,12,11,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399713 : Forces 13 101 14 [3,1,13,9,12,11,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399714 : Forces 13 101 14 [3,1,0,9,12,11,5,10,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340861 : Forces 13 101 13 [3,1,0,9,12,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step399712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340862 : Forces 13 101 13 [3,1,0,9,0,11,5,10,7,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step244849 : Forces 13 101 12 [3,1,0,9,0,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step340859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340860⟩, True.intro⟩, step340861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244850 : Forces 13 101 12 [3,1,0,9,0,0,5,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160352 : Forces 13 101 11 [3,1,0,9,0,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step244846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244847⟩, True.intro⟩, step244848⟩, step244849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244851 : Forces 13 101 12 [3,1,0,9,0,0,5,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244852 : Forces 13 101 12 [3,1,11,9,0,0,5,0,7,10,6,2] [] Required := by
  refine priced 10 [(2,p 0x99283913c52902946)] ?_
  decide +kernel

theorem step340863 : Forces 13 101 13 [3,1,0,9,11,0,5,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340864 : Forces 13 101 13 [3,1,12,9,11,0,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step340865 : Forces 13 101 13 [3,1,0,9,11,12,5,0,7,10,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step340866 : Forces 13 101 13 [3,1,0,9,11,0,5,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244853 : Forces 13 101 12 [3,1,0,9,11,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step340863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340864⟩, True.intro⟩, True.intro⟩, step340865⟩, True.intro⟩, step340866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244854 : Forces 13 101 12 [3,1,0,9,0,11,5,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step244855 : Forces 13 101 12 [3,1,0,9,0,0,5,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step160353 : Forces 13 101 11 [3,1,0,9,0,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step244851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244852⟩, True.intro⟩, step244853⟩, step244854⟩, True.intro⟩, step244855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95751 : Forces 13 101 10 [3,1,0,9,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step160348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160349⟩, True.intro⟩, step160350⟩, step160351⟩, True.intro⟩, step160352⟩, True.intro⟩, step160353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160354 : Forces 13 101 11 [3,1,0,0,9,0,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step340867 : Forces 13 101 13 [3,1,10,0,9,0,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step399715 : Forces 13 101 14 [3,1,10,12,9,0,5,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step399716 : Forces 13 101 14 [3,1,10,12,9,13,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step443730 : Forces 13 101 16 [3,1,10,12,9,0,5,13,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step443731 : Forces 13 101 16 [3,1,10,12,9,15,5,13,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step443732 : Forces 13 101 16 [3,1,10,12,9,0,5,13,7,15,6,2] [] Required := by
  refine collision 1 4 9 12 23 ?_
  decide +kernel

theorem step430467 : Forces 13 101 15 [3,1,10,12,9,0,5,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step443730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399717 : Forces 13 101 14 [3,1,10,12,9,0,5,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430467
  decide +kernel

theorem step399718 : Forces 13 101 14 [3,1,10,12,9,0,5,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340868 : Forces 13 101 13 [3,1,10,12,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step399715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399716⟩, True.intro⟩, step399717⟩, True.intro⟩, step399718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399719 : Forces 13 101 14 [3,1,10,0,9,12,5,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443733 : Forces 13 101 16 [3,1,10,13,9,12,5,0,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443734 : Forces 13 101 16 [3,1,10,13,9,12,5,15,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step443735 : Forces 13 101 16 [3,1,10,13,9,12,5,0,7,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430468 : Forces 13 101 15 [3,1,10,13,9,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step443733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443734⟩, True.intro⟩, step443735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399720 : Forces 13 101 14 [3,1,10,13,9,12,5,0,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430468
  decide +kernel

theorem step443736 : Forces 13 101 16 [3,1,10,0,9,12,5,13,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443737 : Forces 13 101 16 [3,1,10,15,9,12,5,13,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443738 : Forces 13 101 16 [3,1,10,0,9,12,5,13,7,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step430469 : Forces 13 101 15 [3,1,10,0,9,12,5,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step443736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399721 : Forces 13 101 14 [3,1,10,0,9,12,5,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430469
  decide +kernel

theorem step399722 : Forces 13 101 14 [3,1,10,0,9,12,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340869 : Forces 13 101 13 [3,1,10,0,9,12,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step399719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399721⟩, True.intro⟩, step399722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399723 : Forces 13 101 14 [3,1,10,0,9,0,5,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step399724 : Forces 13 101 14 [3,1,10,13,9,0,5,12,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step443739 : Forces 13 101 16 [3,1,10,0,9,13,5,12,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443740 : Forces 13 101 16 [3,1,10,15,9,13,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step443741 : Forces 13 101 16 [3,1,10,0,9,13,5,12,7,15,6,2] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step430470 : Forces 13 101 15 [3,1,10,0,9,13,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step443739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399725 : Forces 13 101 14 [3,1,10,0,9,13,5,12,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430470
  decide +kernel

theorem step399726 : Forces 13 101 14 [3,1,10,0,9,0,5,12,7,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step340870 : Forces 13 101 13 [3,1,10,0,9,0,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step399723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399724⟩, True.intro⟩, step399725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340871 : Forces 13 101 13 [3,1,10,0,9,0,5,0,7,12,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step244856 : Forces 13 101 12 [3,1,10,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step340867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step340868⟩, True.intro⟩, step340869⟩, True.intro⟩, step340870⟩, True.intro⟩, step340871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160355 : Forces 13 101 11 [3,1,10,0,9,0,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step244856
  decide +kernel

theorem step244857 : Forces 13 101 12 [3,1,0,10,9,0,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244858 : Forces 13 101 12 [3,1,11,10,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step340872 : Forces 13 101 13 [3,1,0,10,9,11,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340873 : Forces 13 101 13 [3,1,12,10,9,11,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step340874 : Forces 13 101 13 [3,1,0,10,9,11,5,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step340875 : Forces 13 101 13 [3,1,0,10,9,11,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step244859 : Forces 13 101 12 [3,1,0,10,9,11,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step340872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340873⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340874⟩, True.intro⟩, step340875⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340876 : Forces 13 101 13 [3,1,0,10,9,0,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step340877 : Forces 13 101 13 [3,1,12,10,9,0,5,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step399727 : Forces 13 101 14 [3,1,0,10,9,12,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399728 : Forces 13 101 14 [3,1,13,10,9,12,5,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step399729 : Forces 13 101 14 [3,1,0,10,9,12,5,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340878 : Forces 13 101 13 [3,1,0,10,9,12,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step399727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340879 : Forces 13 101 13 [3,1,0,10,9,0,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244860 : Forces 13 101 12 [3,1,0,10,9,0,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step340876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340877⟩, True.intro⟩, True.intro⟩, step340878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244861 : Forces 13 101 12 [3,1,0,10,9,0,5,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160356 : Forces 13 101 11 [3,1,0,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step244857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244858⟩, True.intro⟩, True.intro⟩, step244859⟩, True.intro⟩, step244860⟩, True.intro⟩, step244861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244862 : Forces 13 101 12 [3,1,0,0,9,10,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step244863 : Forces 13 101 12 [3,1,11,0,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340880 : Forces 13 101 13 [3,1,0,11,9,10,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340881 : Forces 13 101 13 [3,1,12,11,9,10,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step340882 : Forces 13 101 13 [3,1,0,11,9,10,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step340883 : Forces 13 101 13 [3,1,0,11,9,10,5,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step244864 : Forces 13 101 12 [3,1,0,11,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step340880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340882⟩, True.intro⟩, step340883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340884 : Forces 13 101 13 [3,1,0,0,9,10,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340885 : Forces 13 101 13 [3,1,12,0,9,10,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399730 : Forces 13 101 14 [3,1,0,12,9,10,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399731 : Forces 13 101 14 [3,1,13,12,9,10,5,11,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step399732 : Forces 13 101 14 [3,1,0,12,9,10,5,11,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340886 : Forces 13 101 13 [3,1,0,12,9,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step399730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340887 : Forces 13 101 13 [3,1,0,0,9,10,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244865 : Forces 13 101 12 [3,1,0,0,9,10,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step340884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340885⟩, step340886⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244866 : Forces 13 101 12 [3,1,0,0,9,10,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160357 : Forces 13 101 11 [3,1,0,0,9,10,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step244862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244863⟩, step244864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244865⟩, True.intro⟩, step244866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244867 : Forces 13 101 12 [3,1,0,0,9,0,5,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step244868 : Forces 13 101 12 [3,1,11,0,9,0,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340888 : Forces 13 101 13 [3,1,0,11,9,0,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step430471 : Forces 13 101 15 [3,1,12,11,9,0,5,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step430472 : Forces 13 101 15 [3,1,12,11,9,14,5,10,7,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step430473 : Forces 13 101 15 [3,1,12,11,9,0,5,10,7,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step399733 : Forces 13 101 14 [3,1,12,11,9,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step430471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340889 : Forces 13 101 13 [3,1,12,11,9,0,5,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step399733
  decide +kernel

theorem step340890 : Forces 13 101 13 [3,1,0,11,9,12,5,10,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step340891 : Forces 13 101 13 [3,1,0,11,9,0,5,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step244869 : Forces 13 101 12 [3,1,0,11,9,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step340888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340889⟩, True.intro⟩, True.intro⟩, step340890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340892 : Forces 13 101 13 [3,1,0,0,9,11,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340893 : Forces 13 101 13 [3,1,12,0,9,11,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step399734 : Forces 13 101 14 [3,1,0,12,9,11,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399735 : Forces 13 101 14 [3,1,13,12,9,11,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399736 : Forces 13 101 14 [3,1,0,12,9,11,5,10,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340894 : Forces 13 101 13 [3,1,0,12,9,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step399734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340895 : Forces 13 101 13 [3,1,0,0,9,11,5,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step244870 : Forces 13 101 12 [3,1,0,0,9,11,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step340892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340893⟩, step340894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244871 : Forces 13 101 12 [3,1,0,0,9,0,5,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160358 : Forces 13 101 11 [3,1,0,0,9,0,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step244867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244868⟩, step244869⟩, True.intro⟩, step244870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244872 : Forces 13 101 12 [3,1,0,0,9,0,5,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244873 : Forces 13 101 12 [3,1,11,0,9,0,5,0,7,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step340896 : Forces 13 101 13 [3,1,0,11,9,0,5,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340897 : Forces 13 101 13 [3,1,12,11,9,0,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step340898 : Forces 13 101 13 [3,1,0,11,9,12,5,0,7,10,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step340899 : Forces 13 101 13 [3,1,0,11,9,0,5,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244874 : Forces 13 101 12 [3,1,0,11,9,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step340896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340897⟩, True.intro⟩, True.intro⟩, step340898⟩, True.intro⟩, step340899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244875 : Forces 13 101 12 [3,1,0,0,9,11,5,0,7,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step244876 : Forces 13 101 12 [3,1,0,0,9,0,5,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step160359 : Forces 13 101 11 [3,1,0,0,9,0,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step244872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244873⟩, step244874⟩, True.intro⟩, step244875⟩, True.intro⟩, step244876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95752 : Forces 13 101 10 [3,1,0,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step160354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160355⟩, step160356⟩, True.intro⟩, step160357⟩, True.intro⟩, step160358⟩, True.intro⟩, step160359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160360 : Forces 13 101 11 [3,1,0,0,0,9,5,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step160361 : Forces 13 101 11 [3,1,10,0,0,9,5,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step244877 : Forces 13 101 12 [3,1,0,10,0,9,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step399737 : Forces 13 101 14 [3,1,11,10,0,9,5,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step399738 : Forces 13 101 14 [3,1,11,10,13,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step399739 : Forces 13 101 14 [3,1,11,10,0,9,5,13,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step399740 : Forces 13 101 14 [3,1,11,10,0,9,5,0,7,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step340900 : Forces 13 101 13 [3,1,11,10,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step399737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399738⟩, True.intro⟩, True.intro⟩, step399739⟩, True.intro⟩, step399740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244878 : Forces 13 101 12 [3,1,11,10,0,9,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step340900
  decide +kernel

theorem step340901 : Forces 13 101 13 [3,1,0,10,11,9,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340902 : Forces 13 101 13 [3,1,12,10,11,9,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step399741 : Forces 13 101 14 [3,1,0,10,11,9,5,12,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399742 : Forces 13 101 14 [3,1,13,10,11,9,5,12,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step399743 : Forces 13 101 14 [3,1,0,10,11,9,5,12,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step340903 : Forces 13 101 13 [3,1,0,10,11,9,5,12,7,0,6,2] [] Required := by
  refine splitGap ?_ step399741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340904 : Forces 13 101 13 [3,1,0,10,11,9,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step244879 : Forces 13 101 12 [3,1,0,10,11,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step340901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340903⟩, True.intro⟩, step340904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340905 : Forces 13 101 13 [3,1,0,10,0,9,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340906 : Forces 13 101 13 [3,1,12,10,0,9,5,11,7,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step399744 : Forces 13 101 14 [3,1,0,10,12,9,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399745 : Forces 13 101 14 [3,1,13,10,12,9,5,11,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step399746 : Forces 13 101 14 [3,1,0,10,12,9,5,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340907 : Forces 13 101 13 [3,1,0,10,12,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step399744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340908 : Forces 13 101 13 [3,1,0,10,0,9,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244880 : Forces 13 101 12 [3,1,0,10,0,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step340905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340906⟩, True.intro⟩, step340907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340909 : Forces 13 101 13 [3,1,0,10,0,9,5,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340910 : Forces 13 101 13 [3,1,12,10,0,9,5,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step340911 : Forces 13 101 13 [3,1,0,10,12,9,5,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step340912 : Forces 13 101 13 [3,1,0,10,0,9,5,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step244881 : Forces 13 101 12 [3,1,0,10,0,9,5,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step340909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340910⟩, True.intro⟩, step340911⟩, True.intro⟩, True.intro⟩, step340912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160362 : Forces 13 101 11 [3,1,0,10,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step244877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244878⟩, True.intro⟩, step244879⟩, True.intro⟩, True.intro⟩, step244880⟩, True.intro⟩, step244881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244882 : Forces 13 101 12 [3,1,0,0,10,9,5,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step399747 : Forces 13 101 14 [3,1,11,0,10,9,5,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step399748 : Forces 13 101 14 [3,1,11,13,10,9,5,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step449030 : Forces 13 101 17 [3,1,11,0,10,9,5,13,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449031 : Forces 13 101 17 [3,1,11,16,10,9,5,13,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step449032 : Forces 13 101 17 [3,1,11,0,10,9,5,13,7,16,6,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step443742 : Forces 13 101 16 [3,1,11,0,10,9,5,13,7,0,6,2] [] Required := by
  refine splitGap ?_ step449030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430474 : Forces 13 101 15 [3,1,11,0,10,9,5,13,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step443742
  decide +kernel

theorem step399749 : Forces 13 101 14 [3,1,11,0,10,9,5,13,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step430474
  decide +kernel

theorem step399750 : Forces 13 101 14 [3,1,11,0,10,9,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340913 : Forces 13 101 13 [3,1,11,0,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step399747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step399748⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399749⟩, True.intro⟩, step399750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244883 : Forces 13 101 12 [3,1,11,0,10,9,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step340913
  decide +kernel

theorem step340914 : Forces 13 101 13 [3,1,0,11,10,9,5,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step340915 : Forces 13 101 13 [3,1,12,11,10,9,5,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step340916 : Forces 13 101 13 [3,1,0,11,10,9,5,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step340917 : Forces 13 101 13 [3,1,0,11,10,9,5,0,7,12,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step244884 : Forces 13 101 12 [3,1,0,11,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step340914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340916⟩, True.intro⟩, step340917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340918 : Forces 13 101 13 [3,1,0,0,10,9,5,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340919 : Forces 13 101 13 [3,1,12,0,10,9,5,11,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step399751 : Forces 13 101 14 [3,1,0,12,10,9,5,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399752 : Forces 13 101 14 [3,1,13,12,10,9,5,11,7,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step399753 : Forces 13 101 14 [3,1,0,12,10,9,5,11,7,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step340920 : Forces 13 101 13 [3,1,0,12,10,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step399751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340921 : Forces 13 101 13 [3,1,0,0,10,9,5,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step244885 : Forces 13 101 12 [3,1,0,0,10,9,5,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step340918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340919⟩, step340920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244886 : Forces 13 101 12 [3,1,0,0,10,9,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160363 : Forces 13 101 11 [3,1,0,0,10,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step244882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244883⟩, step244884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244885⟩, True.intro⟩, step244886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244887 : Forces 13 101 12 [3,1,0,0,0,9,5,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step244888 : Forces 13 101 12 [3,1,11,0,0,9,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step340922 : Forces 13 101 13 [3,1,0,11,0,9,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340923 : Forces 13 101 13 [3,1,12,11,0,9,5,10,7,0,6,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step399754 : Forces 13 101 14 [3,1,0,11,12,9,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399755 : Forces 13 101 14 [3,1,13,11,12,9,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399756 : Forces 13 101 14 [3,1,0,11,12,9,5,10,7,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step340924 : Forces 13 101 13 [3,1,0,11,12,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step399754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340925 : Forces 13 101 13 [3,1,0,11,0,9,5,10,7,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step244889 : Forces 13 101 12 [3,1,0,11,0,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step340922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340923⟩, True.intro⟩, step340924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340926 : Forces 13 101 13 [3,1,0,0,11,9,5,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step340927 : Forces 13 101 13 [3,1,12,0,11,9,5,10,7,0,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x64b52458841842082102),(2222,p 0xb5282108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step399757 : Forces 13 101 14 [3,1,0,12,11,9,5,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399758 : Forces 13 101 14 [3,1,13,12,11,9,5,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step399759 : Forces 13 101 14 [3,1,0,12,11,9,5,10,7,13,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step340928 : Forces 13 101 13 [3,1,0,12,11,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step399757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340929 : Forces 13 101 13 [3,1,0,0,11,9,5,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step244890 : Forces 13 101 12 [3,1,0,0,11,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step340926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340927⟩, step340928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244891 : Forces 13 101 12 [3,1,0,0,0,9,5,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step160364 : Forces 13 101 11 [3,1,0,0,0,9,5,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step244887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244888⟩, step244889⟩, step244890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244892 : Forces 13 101 12 [3,1,0,0,0,9,5,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step244893 : Forces 13 101 12 [3,1,11,0,0,9,5,0,7,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step340930 : Forces 13 101 13 [3,1,0,11,0,9,5,0,7,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step340931 : Forces 13 101 13 [3,1,12,11,0,9,5,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step340932 : Forces 13 101 13 [3,1,0,11,12,9,5,0,7,10,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step340933 : Forces 13 101 13 [3,1,0,11,0,9,5,12,7,10,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step244894 : Forces 13 101 12 [3,1,0,11,0,9,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step340930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340931⟩, True.intro⟩, step340932⟩, True.intro⟩, True.intro⟩, step340933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244895 : Forces 13 101 12 [3,1,0,0,11,9,5,0,7,10,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step244896 : Forces 13 101 12 [3,1,0,0,0,9,5,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step160365 : Forces 13 101 11 [3,1,0,0,0,9,5,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step244892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244893⟩, step244894⟩, step244895⟩, True.intro⟩, True.intro⟩, step244896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95753 : Forces 13 101 10 [3,1,0,0,0,9,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step160360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160361⟩, step160362⟩, step160363⟩, True.intro⟩, True.intro⟩, step160364⟩, True.intro⟩, step160365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160366 : Forces 13 101 11 [3,1,0,0,0,0,5,9,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step160367 : Forces 13 101 11 [3,1,10,0,0,0,5,9,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step244897 : Forces 13 101 12 [3,1,0,10,0,0,5,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244898 : Forces 13 101 12 [3,1,11,10,0,0,5,9,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step244899 : Forces 13 101 12 [3,1,0,10,11,0,5,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step244900 : Forces 13 101 12 [3,1,0,10,0,11,5,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244901 : Forces 13 101 12 [3,1,0,10,0,0,5,9,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160368 : Forces 13 101 11 [3,1,0,10,0,0,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step244897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244898⟩, True.intro⟩, step244899⟩, step244900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244902 : Forces 13 101 12 [3,1,0,0,10,0,5,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step244903 : Forces 13 101 12 [3,1,11,0,10,0,5,9,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step244904 : Forces 13 101 12 [3,1,0,11,10,0,5,9,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step244905 : Forces 13 101 12 [3,1,0,0,10,11,5,9,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244906 : Forces 13 101 12 [3,1,0,0,10,0,5,9,7,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160369 : Forces 13 101 11 [3,1,0,0,10,0,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step244902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244903⟩, step244904⟩, True.intro⟩, step244905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244907 : Forces 13 101 12 [3,1,0,0,0,10,5,9,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step244908 : Forces 13 101 12 [3,1,11,0,0,10,5,9,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step340934 : Forces 13 101 13 [3,1,0,11,0,10,5,9,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step340935 : Forces 13 101 13 [3,1,12,11,0,10,5,9,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step399760 : Forces 13 101 14 [3,1,0,11,12,10,5,9,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step399761 : Forces 13 101 14 [3,1,13,11,12,10,5,9,7,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step399762 : Forces 13 101 14 [3,1,0,11,12,10,5,9,7,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step340936 : Forces 13 101 13 [3,1,0,11,12,10,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step399760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340937 : Forces 13 101 13 [3,1,0,11,0,10,5,9,7,12,6,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step244909 : Forces 13 101 12 [3,1,0,11,0,10,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step340934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340935⟩, True.intro⟩, step340936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244910 : Forces 13 101 12 [3,1,0,0,11,10,5,9,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step244911 : Forces 13 101 12 [3,1,0,0,0,10,5,9,7,11,6,2] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step160370 : Forces 13 101 11 [3,1,0,0,0,10,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step244907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244908⟩, step244909⟩, step244910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160371 : Forces 13 101 11 [3,1,0,0,0,0,5,9,7,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step95754 : Forces 13 101 10 [3,1,0,0,0,0,5,9,7,0,6,2] [] Required := by
  refine splitGap ?_ step160366 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160367⟩, step160368⟩, step160369⟩, step160370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160372 : Forces 13 101 11 [3,1,0,0,0,0,5,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step160373 : Forces 13 101 11 [3,1,10,0,0,0,5,0,7,9,6,2] [] Required := by
  refine priced 10000 [(345,p 0x54941c89e68841842082102),(689,p 0x4c941c89e68841842082102),(345,p 0x4c941c79a58841842082102),(690,p 0x4c841c79a2908),(345,p 0x4c841c7962908)] ?_
  decide +kernel

theorem step244912 : Forces 13 101 12 [3,1,0,10,0,0,5,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step244913 : Forces 13 101 12 [3,1,11,10,0,0,5,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step340938 : Forces 13 101 13 [3,1,0,10,11,0,5,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340939 : Forces 13 101 13 [3,1,12,10,11,0,5,0,7,9,6,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step340940 : Forces 13 101 13 [3,1,0,10,11,12,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340941 : Forces 13 101 13 [3,1,0,10,11,0,5,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244914 : Forces 13 101 12 [3,1,0,10,11,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step340938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340939⟩, True.intro⟩, True.intro⟩, step340940⟩, True.intro⟩, step340941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244915 : Forces 13 101 12 [3,1,0,10,0,11,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step244916 : Forces 13 101 12 [3,1,0,10,0,0,5,11,7,9,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step160374 : Forces 13 101 11 [3,1,0,10,0,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step244912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244913⟩, True.intro⟩, step244914⟩, step244915⟩, True.intro⟩, step244916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244917 : Forces 13 101 12 [3,1,0,0,10,0,5,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step244918 : Forces 13 101 12 [3,1,11,0,10,0,5,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step340942 : Forces 13 101 13 [3,1,0,11,10,0,5,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step340943 : Forces 13 101 13 [3,1,12,11,10,0,5,0,7,9,6,2] [] Required := by
  refine collision 1 4 8 12 24 ?_
  decide +kernel

theorem step340944 : Forces 13 101 13 [3,1,0,11,10,12,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step340945 : Forces 13 101 13 [3,1,0,11,10,0,5,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step244919 : Forces 13 101 12 [3,1,0,11,10,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step340942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340943⟩, True.intro⟩, True.intro⟩, step340944⟩, True.intro⟩, step340945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244920 : Forces 13 101 12 [3,1,0,0,10,11,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step244921 : Forces 13 101 12 [3,1,0,0,10,0,5,11,7,9,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step160375 : Forces 13 101 11 [3,1,0,0,10,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step244917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244918⟩, step244919⟩, True.intro⟩, step244920⟩, True.intro⟩, step244921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160376 : Forces 13 101 11 [3,1,0,0,0,10,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step160377 : Forces 13 101 11 [3,1,0,0,0,0,5,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step95755 : Forces 13 101 10 [3,1,0,0,0,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step160372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160373⟩, step160374⟩, step160375⟩, step160376⟩, True.intro⟩, step160377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46665 : Forces 13 101 9 [3,1,0,0,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step95749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95750⟩, step95751⟩, step95752⟩, step95753⟩, True.intro⟩, step95754⟩, True.intro⟩, step95755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20401 : Forces 13 101 8 [3,1,0,0,0,0,5,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46665
  decide +kernel

end Pure13L101
