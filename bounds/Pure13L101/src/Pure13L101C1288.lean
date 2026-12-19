import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step140285 : Forces 13 101 11 [1,4,0,0,7,0,3,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140286 : Forces 13 101 11 [1,4,10,0,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step140287 : Forces 13 101 11 [1,4,0,10,7,0,3,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step140288 : Forces 13 101 11 [1,4,0,0,7,10,3,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step217832 : Forces 13 101 12 [1,4,0,0,7,0,3,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217833 : Forces 13 101 12 [1,4,11,0,7,0,3,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310848 : Forces 13 101 13 [1,4,0,11,7,0,3,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step310849 : Forces 13 101 13 [1,4,12,11,7,0,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310850 : Forces 13 101 13 [1,4,0,11,7,12,3,10,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310851 : Forces 13 101 13 [1,4,0,11,7,0,3,10,12,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step217834 : Forces 13 101 12 [1,4,0,11,7,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step310848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310849⟩, True.intro⟩, True.intro⟩, step310850⟩, True.intro⟩, True.intro⟩, step310851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310852 : Forces 13 101 13 [1,4,0,0,7,11,3,10,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step310853 : Forces 13 101 13 [1,4,12,0,7,11,3,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310854 : Forces 13 101 13 [1,4,0,12,7,11,3,10,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step310855 : Forces 13 101 13 [1,4,0,0,7,11,3,10,12,9,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step217835 : Forces 13 101 12 [1,4,0,0,7,11,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step310852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310853⟩, step310854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310856 : Forces 13 101 13 [1,4,0,0,7,0,3,10,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step310857 : Forces 13 101 13 [1,4,12,0,7,0,3,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310858 : Forces 13 101 13 [1,4,0,12,7,0,3,10,11,9,6,2] [] Required := by
  refine priced 10003 [(526,p 0x4c8314398834518828c2),(527,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step310859 : Forces 13 101 13 [1,4,0,0,7,12,3,10,11,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step217836 : Forces 13 101 12 [1,4,0,0,7,0,3,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step310856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310857⟩, step310858⟩, True.intro⟩, step310859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140289 : Forces 13 101 11 [1,4,0,0,7,0,3,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step217832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217833⟩, step217834⟩, True.intro⟩, step217835⟩, True.intro⟩, True.intro⟩, step217836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217837 : Forces 13 101 12 [1,4,0,0,7,0,3,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217838 : Forces 13 101 12 [1,4,11,0,7,0,3,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step310860 : Forces 13 101 13 [1,4,0,11,7,0,3,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310861 : Forces 13 101 13 [1,4,12,11,7,0,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310862 : Forces 13 101 13 [1,4,0,11,7,12,3,0,10,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step310863 : Forces 13 101 13 [1,4,0,11,7,0,3,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217839 : Forces 13 101 12 [1,4,0,11,7,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step310860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310861⟩, True.intro⟩, True.intro⟩, step310862⟩, True.intro⟩, step310863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310864 : Forces 13 101 13 [1,4,0,0,7,11,3,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step310865 : Forces 13 101 13 [1,4,12,0,7,11,3,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310866 : Forces 13 101 13 [1,4,0,12,7,11,3,0,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step310867 : Forces 13 101 13 [1,4,0,0,7,11,3,12,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217840 : Forces 13 101 12 [1,4,0,0,7,11,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step310864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310865⟩, step310866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310867⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310868 : Forces 13 101 13 [1,4,0,0,7,0,3,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step310869 : Forces 13 101 13 [1,4,12,0,7,0,3,11,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step310870 : Forces 13 101 13 [1,4,0,12,7,0,3,11,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step310871 : Forces 13 101 13 [1,4,0,0,7,12,3,11,10,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step217841 : Forces 13 101 12 [1,4,0,0,7,0,3,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step310868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310869⟩, step310870⟩, True.intro⟩, step310871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140290 : Forces 13 101 11 [1,4,0,0,7,0,3,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step217837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217838⟩, step217839⟩, True.intro⟩, step217840⟩, True.intro⟩, step217841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79753 : Forces 13 101 10 [1,4,0,0,7,0,3,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step140285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140286⟩, step140287⟩, True.intro⟩, step140288⟩, True.intro⟩, step140289⟩, step140290⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
