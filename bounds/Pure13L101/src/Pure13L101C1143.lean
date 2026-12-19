import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75871 : Forces 13 101 10 [1,4,0,0,3,0,0,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step75872 : Forces 13 101 10 [1,4,9,0,3,0,0,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step135928 : Forces 13 101 11 [1,4,0,9,3,0,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step135929 : Forces 13 101 11 [1,4,10,9,3,0,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135930 : Forces 13 101 11 [1,4,0,9,3,10,0,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step212821 : Forces 13 101 12 [1,4,0,9,3,0,10,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212822 : Forces 13 101 12 [1,4,11,9,3,0,10,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step212823 : Forces 13 101 12 [1,4,0,9,3,11,10,0,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x32b928388418420a34518828c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step419149 : Forces 13 101 15 [1,4,0,9,3,0,10,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419150 : Forces 13 101 15 [1,4,14,9,3,0,10,11,0,7,6,2] [] Required := by
  refine priced 7 [(1,p 0x64a4a04a4e4473143988)] ?_
  decide +kernel

theorem step419151 : Forces 13 101 15 [1,4,0,9,3,14,10,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419152 : Forces 13 101 15 [1,4,0,9,3,0,10,11,14,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step378500 : Forces 13 101 14 [1,4,0,9,3,0,10,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step419149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419150⟩, True.intro⟩, True.intro⟩, step419151⟩, True.intro⟩, True.intro⟩, step419152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305600 : Forces 13 101 13 [1,4,0,9,3,0,10,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step378500
  decide +kernel

theorem step212824 : Forces 13 101 12 [1,4,0,9,3,0,10,11,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step305600
  decide +kernel

theorem step212825 : Forces 13 101 12 [1,4,0,9,3,0,10,0,11,7,6,2] [] Required := by
  refine priced 9999 [(769,p 0x2a4a0e3c731431882c518828c2),(3077,p 0x421034631418c6),(3077,p 0x4210)] ?_
  decide +kernel

theorem step135931 : Forces 13 101 11 [1,4,0,9,3,0,10,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step212821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212822⟩, True.intro⟩, True.intro⟩, step212823⟩, True.intro⟩, step212824⟩, step212825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212826 : Forces 13 101 12 [1,4,0,9,3,0,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step212827 : Forces 13 101 12 [1,4,11,9,3,0,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step212828 : Forces 13 101 12 [1,4,0,9,3,11,0,10,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x64b4a0990730839439c834518828c2),(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step419153 : Forces 13 101 15 [1,4,0,9,3,0,11,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419154 : Forces 13 101 15 [1,4,14,9,3,0,11,10,0,7,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x3252503c73143188),(1428,p 0x25291a318a)] ?_
  decide +kernel

theorem step419155 : Forces 13 101 15 [1,4,0,9,3,14,11,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419156 : Forces 13 101 15 [1,4,0,9,3,0,11,10,14,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step378501 : Forces 13 101 14 [1,4,0,9,3,0,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step419153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419154⟩, True.intro⟩, True.intro⟩, step419155⟩, True.intro⟩, True.intro⟩, step419156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305601 : Forces 13 101 13 [1,4,0,9,3,0,11,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step378501
  decide +kernel

theorem step212829 : Forces 13 101 12 [1,4,0,9,3,0,11,10,0,7,6,2] [] Required := by
  refine advance 3 5 ?_ step305601
  decide +kernel

theorem step212830 : Forces 13 101 12 [1,4,0,9,3,0,0,10,11,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x133c731439882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step135932 : Forces 13 101 11 [1,4,0,9,3,0,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step212826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212827⟩, True.intro⟩, True.intro⟩, step212828⟩, step212829⟩, True.intro⟩, step212830⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135933 : Forces 13 101 11 [1,4,0,9,3,0,0,0,10,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x113c631818c6)] ?_
  decide +kernel

theorem step75873 : Forces 13 101 10 [1,4,0,9,3,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step135928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135929⟩, True.intro⟩, True.intro⟩, step135930⟩, step135931⟩, step135932⟩, step135933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135934 : Forces 13 101 11 [1,4,0,0,3,9,0,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step135935 : Forces 13 101 11 [1,4,10,0,3,9,0,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135936 : Forces 13 101 11 [1,4,0,10,3,9,0,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135937 : Forces 13 101 11 [1,4,0,0,3,9,10,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x4c84202908),(1667,p 0x264210)] ?_
  decide +kernel

theorem step212831 : Forces 13 101 12 [1,4,0,0,3,9,0,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212832 : Forces 13 101 12 [1,4,11,0,3,9,0,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step212833 : Forces 13 101 12 [1,4,0,11,3,9,0,10,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x94a439ce1c318818c2),(6667,p 0x94a439ce)] ?_
  decide +kernel

theorem step419157 : Forces 13 101 15 [1,4,0,0,3,9,11,10,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step419158 : Forces 13 101 15 [1,4,14,0,3,9,11,10,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x5494a02908),(1,p 0x94a42908)] ?_
  decide +kernel

theorem step419159 : Forces 13 101 15 [1,4,0,14,3,9,11,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419160 : Forces 13 101 15 [1,4,0,0,3,9,11,10,14,7,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step378502 : Forces 13 101 14 [1,4,0,0,3,9,11,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step419157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419158⟩, step419159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305602 : Forces 13 101 13 [1,4,0,0,3,9,11,10,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step378502
  decide +kernel

theorem step212834 : Forces 13 101 12 [1,4,0,0,3,9,11,10,0,7,6,2] [] Required := by
  refine advance 4 6 ?_ step305602
  decide +kernel

theorem step212835 : Forces 13 101 12 [1,4,0,0,3,9,0,10,11,7,6,2] [] Required := by
  refine priced 10 [(2,p 0x111ce60e728d1c318818c2),(1,p 0xe738b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step135938 : Forces 13 101 11 [1,4,0,0,3,9,0,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step212831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212832⟩, step212833⟩, True.intro⟩, True.intro⟩, step212834⟩, True.intro⟩, step212835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135939 : Forces 13 101 11 [1,4,0,0,3,9,0,0,10,7,6,2] [] Required := by
  refine priced 10000 [(2000,p 0x4d11ce60e728d1c318818c2),(1333,p 0x98e738b1c318818c2),(667,p 0x4c739c2908)] ?_
  decide +kernel

theorem step75874 : Forces 13 101 10 [1,4,0,0,3,9,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step135934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135935⟩, step135936⟩, True.intro⟩, True.intro⟩, step135937⟩, step135938⟩, step135939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135940 : Forces 13 101 11 [1,4,0,0,3,0,9,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135941 : Forces 13 101 11 [1,4,10,0,3,0,9,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135942 : Forces 13 101 11 [1,4,0,10,3,0,9,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135943 : Forces 13 101 11 [1,4,0,0,3,10,9,0,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step212836 : Forces 13 101 12 [1,4,0,0,3,0,9,10,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212837 : Forces 13 101 12 [1,4,11,0,3,0,9,10,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step305603 : Forces 13 101 13 [1,4,0,11,3,0,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305604 : Forces 13 101 13 [1,4,12,11,3,0,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step305605 : Forces 13 101 13 [1,4,0,11,3,12,9,10,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step305606 : Forces 13 101 13 [1,4,0,11,3,0,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212838 : Forces 13 101 12 [1,4,0,11,3,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step305603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305604⟩, True.intro⟩, True.intro⟩, step305605⟩, True.intro⟩, True.intro⟩, step305606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305607 : Forces 13 101 13 [1,4,0,0,3,11,9,10,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step305608 : Forces 13 101 13 [1,4,12,0,3,11,9,10,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step305609 : Forces 13 101 13 [1,4,0,12,3,11,9,10,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305610 : Forces 13 101 13 [1,4,0,0,3,11,9,10,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212839 : Forces 13 101 12 [1,4,0,0,3,11,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step305607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305608⟩, step305609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305611 : Forces 13 101 13 [1,4,0,0,3,0,9,10,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305612 : Forces 13 101 13 [1,4,12,0,3,0,9,10,11,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x3c63142908),(1,p 0x63182908)] ?_
  decide +kernel

theorem step305613 : Forces 13 101 13 [1,4,0,12,3,0,9,10,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305614 : Forces 13 101 13 [1,4,0,0,3,12,9,10,11,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step212840 : Forces 13 101 12 [1,4,0,0,3,0,9,10,11,7,6,2] [] Required := by
  refine splitGap ?_ step305611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305612⟩, step305613⟩, True.intro⟩, step305614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135944 : Forces 13 101 11 [1,4,0,0,3,0,9,10,0,7,6,2] [] Required := by
  refine splitGap ?_ step212836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212837⟩, step212838⟩, True.intro⟩, step212839⟩, True.intro⟩, True.intro⟩, step212840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212841 : Forces 13 101 12 [1,4,0,0,3,0,9,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212842 : Forces 13 101 12 [1,4,11,0,3,0,9,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step305615 : Forces 13 101 13 [1,4,0,11,3,0,9,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305616 : Forces 13 101 13 [1,4,12,11,3,0,9,0,10,7,6,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step305617 : Forces 13 101 13 [1,4,0,11,3,12,9,0,10,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step446843 : Forces 13 101 17 [1,4,0,11,3,0,9,12,10,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step446844 : Forces 13 101 17 [1,4,16,11,3,0,9,12,10,7,6,2] [] Required := by
  refine collision 0 5 7 11 35 ?_
  decide +kernel

theorem step446845 : Forces 13 101 17 [1,4,0,11,3,16,9,12,10,7,6,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step438841 : Forces 13 101 16 [1,4,0,11,3,0,9,12,10,7,6,2] [] Required := by
  refine splitGap ?_ step446843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446844⟩, True.intro⟩, True.intro⟩, step446845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419161 : Forces 13 101 15 [1,4,0,11,3,0,9,12,10,7,6,2] [] Required := by
  refine advance 9 12 ?_ step438841
  decide +kernel

theorem step378503 : Forces 13 101 14 [1,4,0,11,3,0,9,12,10,7,6,2] [] Required := by
  refine advance 3 5 ?_ step419161
  decide +kernel

theorem step305618 : Forces 13 101 13 [1,4,0,11,3,0,9,12,10,7,6,2] [] Required := by
  refine advance 9 11 ?_ step378503
  decide +kernel

theorem step212843 : Forces 13 101 12 [1,4,0,11,3,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step305615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305616⟩, True.intro⟩, True.intro⟩, step305617⟩, True.intro⟩, step305618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212844 : Forces 13 101 12 [1,4,0,0,3,11,9,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step305619 : Forces 13 101 13 [1,4,0,0,3,0,9,11,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305620 : Forces 13 101 13 [1,4,12,0,3,0,9,11,10,7,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step305621 : Forces 13 101 13 [1,4,0,12,3,0,9,11,10,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305622 : Forces 13 101 13 [1,4,0,0,3,12,9,11,10,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step212845 : Forces 13 101 12 [1,4,0,0,3,0,9,11,10,7,6,2] [] Required := by
  refine splitGap ?_ step305619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305620⟩, step305621⟩, True.intro⟩, step305622⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135945 : Forces 13 101 11 [1,4,0,0,3,0,9,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step212841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212842⟩, step212843⟩, True.intro⟩, step212844⟩, True.intro⟩, step212845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75875 : Forces 13 101 10 [1,4,0,0,3,0,9,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step135940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135941⟩, step135942⟩, True.intro⟩, step135943⟩, True.intro⟩, step135944⟩, step135945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135946 : Forces 13 101 11 [1,4,0,0,3,0,0,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step135947 : Forces 13 101 11 [1,4,10,0,3,0,0,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135948 : Forces 13 101 11 [1,4,0,10,3,0,0,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135949 : Forces 13 101 11 [1,4,0,0,3,10,0,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step212846 : Forces 13 101 12 [1,4,0,0,3,0,10,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step212847 : Forces 13 101 12 [1,4,11,0,3,0,10,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step305623 : Forces 13 101 13 [1,4,0,11,3,0,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305624 : Forces 13 101 13 [1,4,12,11,3,0,10,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step305625 : Forces 13 101 13 [1,4,0,11,3,12,10,9,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step305626 : Forces 13 101 13 [1,4,0,11,3,0,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212848 : Forces 13 101 12 [1,4,0,11,3,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step305623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305624⟩, True.intro⟩, True.intro⟩, step305625⟩, True.intro⟩, True.intro⟩, step305626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305627 : Forces 13 101 13 [1,4,0,0,3,11,10,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step305628 : Forces 13 101 13 [1,4,12,0,3,11,10,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a42108)] ?_
  decide +kernel

theorem step305629 : Forces 13 101 13 [1,4,0,12,3,11,10,9,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305630 : Forces 13 101 13 [1,4,0,0,3,11,10,9,12,7,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step212849 : Forces 13 101 12 [1,4,0,0,3,11,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step305627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305628⟩, step305629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305631 : Forces 13 101 13 [1,4,0,0,3,0,10,9,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305632 : Forces 13 101 13 [1,4,12,0,3,0,10,9,11,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x3c63142908),(1,p 0x63182908)] ?_
  decide +kernel

theorem step305633 : Forces 13 101 13 [1,4,0,12,3,0,10,9,11,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305634 : Forces 13 101 13 [1,4,0,0,3,12,10,9,11,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step212850 : Forces 13 101 12 [1,4,0,0,3,0,10,9,11,7,6,2] [] Required := by
  refine splitGap ?_ step305631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305632⟩, step305633⟩, True.intro⟩, step305634⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135950 : Forces 13 101 11 [1,4,0,0,3,0,10,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step212846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212847⟩, step212848⟩, True.intro⟩, step212849⟩, True.intro⟩, True.intro⟩, step212850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212851 : Forces 13 101 12 [1,4,0,0,3,0,0,9,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step212852 : Forces 13 101 12 [1,4,11,0,3,0,0,9,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step212853 : Forces 13 101 12 [1,4,0,11,3,0,0,9,10,7,6,2] [] Required := by
  refine priced 11 [(1,p 0x1544831431882c518828c2),(2,p 0xf34631418c6)] ?_
  decide +kernel

theorem step212854 : Forces 13 101 12 [1,4,0,0,3,11,0,9,10,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] ?_
  decide +kernel

theorem step305635 : Forces 13 101 13 [1,4,0,0,3,0,11,9,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305636 : Forces 13 101 13 [1,4,12,0,3,0,11,9,10,7,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step305637 : Forces 13 101 13 [1,4,0,12,3,0,11,9,10,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305638 : Forces 13 101 13 [1,4,0,0,3,12,11,9,10,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step212855 : Forces 13 101 12 [1,4,0,0,3,0,11,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step305635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305636⟩, step305637⟩, True.intro⟩, step305638⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135951 : Forces 13 101 11 [1,4,0,0,3,0,0,9,10,7,6,2] [] Required := by
  refine splitGap ?_ step212851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212852⟩, step212853⟩, True.intro⟩, step212854⟩, step212855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75876 : Forces 13 101 10 [1,4,0,0,3,0,0,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step135946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135947⟩, step135948⟩, True.intro⟩, step135949⟩, step135950⟩, True.intro⟩, step135951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135952 : Forces 13 101 11 [1,4,0,0,3,0,0,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step135953 : Forces 13 101 11 [1,4,10,0,3,0,0,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step135954 : Forces 13 101 11 [1,4,0,10,3,0,0,0,9,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step135955 : Forces 13 101 11 [1,4,0,0,3,10,0,0,9,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step212856 : Forces 13 101 12 [1,4,0,0,3,0,10,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212857 : Forces 13 101 12 [1,4,11,0,3,0,10,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step305639 : Forces 13 101 13 [1,4,0,11,3,0,10,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step305640 : Forces 13 101 13 [1,4,12,11,3,0,10,0,9,7,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step305641 : Forces 13 101 13 [1,4,0,11,3,12,10,0,9,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step305642 : Forces 13 101 13 [1,4,0,11,3,0,10,12,9,7,6,2] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step212858 : Forces 13 101 12 [1,4,0,11,3,0,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step305639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305640⟩, True.intro⟩, True.intro⟩, step305641⟩, True.intro⟩, step305642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212859 : Forces 13 101 12 [1,4,0,0,3,11,10,0,9,7,6,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step305643 : Forces 13 101 13 [1,4,0,0,3,0,10,11,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step305644 : Forces 13 101 13 [1,4,12,0,3,0,10,11,9,7,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step305645 : Forces 13 101 13 [1,4,0,12,3,0,10,11,9,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step305646 : Forces 13 101 13 [1,4,0,0,3,12,10,11,9,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step212860 : Forces 13 101 12 [1,4,0,0,3,0,10,11,9,7,6,2] [] Required := by
  refine splitGap ?_ step305643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305644⟩, step305645⟩, True.intro⟩, step305646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135956 : Forces 13 101 11 [1,4,0,0,3,0,10,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step212856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212857⟩, step212858⟩, True.intro⟩, step212859⟩, True.intro⟩, step212860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135957 : Forces 13 101 11 [1,4,0,0,3,0,0,10,9,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x3cd18c51618c6)] ?_
  decide +kernel

theorem step75877 : Forces 13 101 10 [1,4,0,0,3,0,0,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step135952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135953⟩, step135954⟩, True.intro⟩, step135955⟩, step135956⟩, step135957⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35677 : Forces 13 101 9 [1,4,0,0,3,0,0,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step75871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75872⟩, step75873⟩, True.intro⟩, step75874⟩, step75875⟩, step75876⟩, step75877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15887 : Forces 13 101 8 [1,4,0,0,3,0,0,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step35677
  decide +kernel

theorem step2916 : Forces 13 101 6 [1,0,4,0,3,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f1483162882),(1,p 0x32cb29a688e628d1083122082),(1,p 0xcb29a689e318a14840e1882)] ?_
  decide +kernel

theorem step2917 : Forces 13 101 6 [1,5,4,0,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1965955344831468a41852082902),(1,p 0xcaa9a279a318a),(1,p 0xbaa9a239ce)] ?_
  decide +kernel

theorem step2918 : Forces 13 101 6 [1,0,4,5,3,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb29a6418a1cc4162882),(1,p 0xcb2ca69a2398a18c4122082),(1,p 0x6594d344f18c50e1882)] ?_
  decide +kernel

theorem step7294 : Forces 13 101 7 [1,0,4,0,3,5,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f1483162882),(1,p 0x196594d320e60e728d1083122082),(1,p 0x32ca69a239cc14840e1882)] ?_
  decide +kernel

theorem step7295 : Forces 13 101 7 [1,6,4,0,3,5,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xcb2caa990730839468a41852082902),(1667,p 0xcaa9a239ce),(555,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step7296 : Forces 13 101 7 [1,0,4,6,3,5,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6596594c939841ca1ce4162882),(1,p 0x32cb29a641cc1ce5122082),(1,p 0x196534d11ce60e1882)] ?_
  decide +kernel

theorem step7297 : Forces 13 101 7 [1,0,4,0,3,5,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step15888 : Forces 13 101 8 [1,0,4,0,3,5,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step15889 : Forces 13 101 8 [1,7,4,0,3,5,0,6,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step15890 : Forces 13 101 8 [1,0,4,7,3,5,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step15891 : Forces 13 101 8 [1,0,4,0,3,5,7,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step15892 : Forces 13 101 8 [1,0,4,0,3,5,0,6,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step15893 : Forces 13 101 8 [1,0,4,0,3,5,0,6,0,7,0,2] [] Required := by
  refine priced 10004 [(244,p 0x64c5a8c98941528e612728f18831a3082),(244,p 0x64c5a8c98941524e612728f18831a3082),(244,p 0x64c5a8c94941120e610728d14830e1882),(488,p 0x64c5a8b94941120e610728d14830e1882),(1097,p 0x316b0a1082)] ?_
  decide +kernel

theorem step135958 : Forces 13 101 11 [1,0,4,0,3,5,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step135959 : Forces 13 101 11 [1,10,4,0,3,5,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(714,p 0x1964c4a0a92730939478e41862083102),(1429,p 0x5494a439ce),(1428,p 0x5294)] ?_
  decide +kernel

theorem step135960 : Forces 13 101 11 [1,0,4,10,3,5,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step135961 : Forces 13 101 11 [1,0,4,0,3,5,10,6,0,0,7,2] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e2d261492932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step135962 : Forces 13 101 11 [1,0,4,0,3,5,0,6,10,0,7,2] [] Required := by
  refine priced 10003 [(789,p 0x19314918a41324e612728d1883162882),(264,p 0x19314918a41324e610728d1883122082),(263,p 0x14a50f1ce60e1882),(263,p 0x52941ce70e1882)] ?_
  decide +kernel

theorem step212861 : Forces 13 101 12 [1,0,4,0,3,5,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step378504 : Forces 13 101 14 [1,11,4,0,3,5,0,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378505 : Forces 13 101 14 [1,11,4,13,3,5,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step378506 : Forces 13 101 14 [1,11,4,0,3,5,13,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step378507 : Forces 13 101 14 [1,11,4,0,3,5,0,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step305647 : Forces 13 101 13 [1,11,4,0,3,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step378504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378505⟩, True.intro⟩, True.intro⟩, step378506⟩, True.intro⟩, step378507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212862 : Forces 13 101 12 [1,11,4,0,3,5,0,6,0,10,7,2] [] Required := by
  refine advance 0 2 ?_ step305647
  decide +kernel

theorem step212863 : Forces 13 101 12 [1,0,4,11,3,5,0,6,0,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step212864 : Forces 13 101 12 [1,0,4,0,3,5,11,6,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step212865 : Forces 13 101 12 [1,0,4,0,3,5,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135963 : Forces 13 101 11 [1,0,4,0,3,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step212861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step212862⟩, True.intro⟩, step212863⟩, True.intro⟩, True.intro⟩, step212864⟩, True.intro⟩, step212865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75878 : Forces 13 101 10 [1,0,4,0,3,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step135958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step135959⟩, True.intro⟩, step135960⟩, True.intro⟩, True.intro⟩, step135961⟩, True.intro⟩, step135962⟩, step135963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35678 : Forces 13 101 9 [1,0,4,0,3,5,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step75878
  decide +kernel

theorem step15894 : Forces 13 101 8 [1,0,4,0,3,5,0,6,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step35678
  decide +kernel

theorem step7298 : Forces 13 101 7 [1,0,4,0,3,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step15888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15889⟩, True.intro⟩, step15890⟩, True.intro⟩, True.intro⟩, step15891⟩, True.intro⟩, step15892⟩, step15893⟩, step15894⟩, True.intro⟩
  decide +kernel

theorem step7299 : Forces 13 101 7 [1,0,4,0,3,5,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step15895 : Forces 13 101 8 [1,0,4,0,3,5,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step15896 : Forces 13 101 8 [1,7,4,0,3,5,0,0,0,6,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step15897 : Forces 13 101 8 [1,0,4,7,3,5,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step15898 : Forces 13 101 8 [1,0,4,0,3,5,7,0,0,6,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step15899 : Forces 13 101 8 [1,0,4,0,3,5,0,7,0,6,0,2] [] Required := by
  refine priced 10004 [(488,p 0x64c5a8c98941524e612728f18831a3082),(244,p 0x64c5a8c94941120e610728d14830e1882),(488,p 0x64c5a8b94941120e610728d14830e1882),(243,p 0x64c5a84a521ce70e1882),(610,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15900 : Forces 13 101 8 [1,0,4,0,3,5,0,0,7,6,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step15901 : Forces 13 101 8 [1,0,4,0,3,5,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(299,p 0x1965320e610728d1883122082),(671,p 0x1955120e610728d1883122082),(448,p 0x1955120e610728d14830e1882),(597,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step7300 : Forces 13 101 7 [1,0,4,0,3,5,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15896⟩, True.intro⟩, step15897⟩, True.intro⟩, True.intro⟩, step15898⟩, step15899⟩, step15900⟩, True.intro⟩, step15901⟩, True.intro⟩
  decide +kernel

theorem step7301 : Forces 13 101 7 [1,0,4,0,3,5,0,0,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step2919 : Forces 13 101 6 [1,0,4,0,3,5,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7295⟩, True.intro⟩, step7296⟩, True.intro⟩, True.intro⟩, step7297⟩, step7298⟩, step7299⟩, step7300⟩, step7301⟩, True.intro⟩
  decide +kernel

end Pure13L101
