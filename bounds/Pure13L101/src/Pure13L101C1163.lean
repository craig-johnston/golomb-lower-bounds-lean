import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36060 : Forces 13 101 9 [1,5,0,0,3,0,0,4,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step136579 : Forces 13 101 11 [1,5,8,0,3,0,0,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step136580 : Forces 13 101 11 [1,5,8,10,3,0,0,4,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step136581 : Forces 13 101 11 [1,5,8,0,3,10,0,4,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step136582 : Forces 13 101 11 [1,5,8,0,3,0,10,4,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step136583 : Forces 13 101 11 [1,5,8,0,3,0,0,4,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step136584 : Forces 13 101 11 [1,5,8,0,3,0,0,4,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step76485 : Forces 13 101 10 [1,5,8,0,3,0,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step136579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step136580⟩, True.intro⟩, step136581⟩, step136582⟩, True.intro⟩, step136583⟩, step136584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36061 : Forces 13 101 9 [1,5,8,0,3,0,0,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76485
  decide +kernel

theorem step36062 : Forces 13 101 9 [1,5,0,8,3,0,0,4,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32c989415448314418834518828c2)] ?_
  decide +kernel

theorem step136585 : Forces 13 101 11 [1,5,0,0,3,8,0,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step306042 : Forces 13 101 13 [1,5,10,0,3,8,0,4,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step306043 : Forces 13 101 13 [1,5,10,12,3,8,0,4,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step306044 : Forces 13 101 13 [1,5,10,0,3,8,12,4,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step306045 : Forces 13 101 13 [1,5,10,0,3,8,0,4,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step378838 : Forces 13 101 14 [1,5,10,0,3,8,0,4,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step378839 : Forces 13 101 14 [1,5,10,13,3,8,0,4,0,12,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step378840 : Forces 13 101 14 [1,5,10,0,3,8,13,4,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step419347 : Forces 13 101 15 [1,5,10,0,3,8,0,4,13,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419348 : Forces 13 101 15 [1,5,10,14,3,8,0,4,13,12,7,2] [] Required := by
  refine collision 1 5 8 11 32 ?_
  decide +kernel

theorem step419349 : Forces 13 101 15 [1,5,10,0,3,8,14,4,13,12,7,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step378841 : Forces 13 101 14 [1,5,10,0,3,8,0,4,13,12,7,2] [] Required := by
  refine splitGap ?_ step419347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419348⟩, True.intro⟩, True.intro⟩, step419349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306046 : Forces 13 101 13 [1,5,10,0,3,8,0,4,0,12,7,2] [] Required := by
  refine splitGap ?_ step378838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378839⟩, True.intro⟩, True.intro⟩, step378840⟩, True.intro⟩, step378841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213329 : Forces 13 101 12 [1,5,10,0,3,8,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step306042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step306043⟩, True.intro⟩, True.intro⟩, step306044⟩, True.intro⟩, step306045⟩, step306046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136586 : Forces 13 101 11 [1,5,10,0,3,8,0,4,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step213329
  decide +kernel

theorem step136587 : Forces 13 101 11 [1,5,0,10,3,8,0,4,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step136588 : Forces 13 101 11 [1,5,0,0,3,8,10,4,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step306047 : Forces 13 101 13 [1,5,0,0,3,8,0,4,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step378842 : Forces 13 101 14 [1,5,12,0,3,8,0,4,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step378843 : Forces 13 101 14 [1,5,12,13,3,8,0,4,10,0,7,2] [] Required := by
  refine priced 97 [(1,p 0x32629231482649cc20e510720738c39c4),(8,p 0xc98a48c520992730839439c8),(1,p 0x64c524990730839439c8),(1,p 0x32629244839839ca)] ?_
  decide +kernel

theorem step378844 : Forces 13 101 14 [1,5,12,0,3,8,13,4,10,0,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step438981 : Forces 13 101 16 [1,5,12,0,3,8,0,4,10,13,7,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step438982 : Forces 13 101 16 [1,5,12,15,3,8,0,4,10,13,7,2] [] Required := by
  refine collision 1 4 8 12 32 ?_
  decide +kernel

theorem step438983 : Forces 13 101 16 [1,5,12,0,3,8,15,4,10,13,7,2] [] Required := by
  refine collision 4 8 8 11 30 ?_
  decide +kernel

theorem step419350 : Forces 13 101 15 [1,5,12,0,3,8,0,4,10,13,7,2] [] Required := by
  refine splitGap ?_ step438981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438982⟩, True.intro⟩, True.intro⟩, step438983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378845 : Forces 13 101 14 [1,5,12,0,3,8,0,4,10,13,7,2] [] Required := by
  refine advance 7 9 ?_ step419350
  decide +kernel

theorem step306048 : Forces 13 101 13 [1,5,12,0,3,8,0,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step378842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378843⟩, True.intro⟩, True.intro⟩, step378844⟩, True.intro⟩, True.intro⟩, step378845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306049 : Forces 13 101 13 [1,5,0,12,3,8,0,4,10,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730939439c834518828c2)] ?_
  decide +kernel

theorem step378846 : Forces 13 101 14 [1,5,0,0,3,8,12,4,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step438984 : Forces 13 101 16 [1,5,13,0,3,8,12,4,10,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438985 : Forces 13 101 16 [1,5,13,15,3,8,12,4,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step438986 : Forces 13 101 16 [1,5,13,0,3,8,12,4,10,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step419351 : Forces 13 101 15 [1,5,13,0,3,8,12,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step438984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378847 : Forces 13 101 14 [1,5,13,0,3,8,12,4,10,0,7,2] [] Required := by
  refine advance 7 9 ?_ step419351
  decide +kernel

theorem step378848 : Forces 13 101 14 [1,5,0,13,3,8,12,4,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step378849 : Forces 13 101 14 [1,5,0,0,3,8,12,4,10,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step306050 : Forces 13 101 13 [1,5,0,0,3,8,12,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step378846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378847⟩, step378848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378850 : Forces 13 101 14 [1,5,0,0,3,8,0,4,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378851 : Forces 13 101 14 [1,5,13,0,3,8,0,4,10,12,7,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step378852 : Forces 13 101 14 [1,5,0,13,3,8,0,4,10,12,7,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step378853 : Forces 13 101 14 [1,5,0,0,3,8,13,4,10,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step306051 : Forces 13 101 13 [1,5,0,0,3,8,0,4,10,12,7,2] [] Required := by
  refine splitGap ?_ step378850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378851⟩, step378852⟩, True.intro⟩, True.intro⟩, step378853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213330 : Forces 13 101 12 [1,5,0,0,3,8,0,4,10,0,7,2] [] Required := by
  refine splitGap ?_ step306047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306048⟩, step306049⟩, True.intro⟩, True.intro⟩, step306050⟩, True.intro⟩, True.intro⟩, step306051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136589 : Forces 13 101 11 [1,5,0,0,3,8,0,4,10,0,7,2] [] Required := by
  refine advance 4 6 ?_ step213330
  decide +kernel

theorem step306052 : Forces 13 101 13 [1,5,0,0,3,8,0,4,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step306053 : Forces 13 101 13 [1,5,12,0,3,8,0,4,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step306054 : Forces 13 101 13 [1,5,0,12,3,8,0,4,0,10,7,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step378854 : Forces 13 101 14 [1,5,0,0,3,8,12,4,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step378855 : Forces 13 101 14 [1,5,13,0,3,8,12,4,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378856 : Forces 13 101 14 [1,5,0,13,3,8,12,4,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step378857 : Forces 13 101 14 [1,5,0,0,3,8,12,4,13,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306055 : Forces 13 101 13 [1,5,0,0,3,8,12,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step378854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378855⟩, step378856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378858 : Forces 13 101 14 [1,5,0,0,3,8,0,4,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step378859 : Forces 13 101 14 [1,5,13,0,3,8,0,4,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step378860 : Forces 13 101 14 [1,5,0,13,3,8,0,4,12,10,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step378861 : Forces 13 101 14 [1,5,0,0,3,8,13,4,12,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step306056 : Forces 13 101 13 [1,5,0,0,3,8,0,4,12,10,7,2] [] Required := by
  refine splitGap ?_ step378858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378859⟩, step378860⟩, True.intro⟩, True.intro⟩, step378861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213331 : Forces 13 101 12 [1,5,0,0,3,8,0,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step306052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306053⟩, step306054⟩, True.intro⟩, True.intro⟩, step306055⟩, True.intro⟩, step306056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136590 : Forces 13 101 11 [1,5,0,0,3,8,0,4,0,10,7,2] [] Required := by
  refine advance 4 6 ?_ step213331
  decide +kernel

theorem step76486 : Forces 13 101 10 [1,5,0,0,3,8,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step136585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136586⟩, step136587⟩, True.intro⟩, True.intro⟩, step136588⟩, True.intro⟩, step136589⟩, step136590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36063 : Forces 13 101 9 [1,5,0,0,3,8,0,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76486
  decide +kernel

theorem step136591 : Forces 13 101 11 [1,5,0,0,3,0,8,4,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213332 : Forces 13 101 12 [1,5,10,0,3,0,8,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step213333 : Forces 13 101 12 [1,5,10,11,3,0,8,4,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step213334 : Forces 13 101 12 [1,5,10,0,3,11,8,4,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a02908),(1,p 0x154c94a02908)] ?_
  decide +kernel

theorem step213335 : Forces 13 101 12 [1,5,10,0,3,0,8,4,11,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step378862 : Forces 13 101 14 [1,5,10,0,3,0,8,4,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step378863 : Forces 13 101 14 [1,5,10,13,3,0,8,4,0,11,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step378864 : Forces 13 101 14 [1,5,10,0,3,13,8,4,0,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step419352 : Forces 13 101 15 [1,5,10,0,3,0,8,4,13,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step419353 : Forces 13 101 15 [1,5,10,14,3,0,8,4,13,11,7,2] [] Required := by
  refine collision 0 5 8 12 33 ?_
  decide +kernel

theorem step419354 : Forces 13 101 15 [1,5,10,0,3,14,8,4,13,11,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step378865 : Forces 13 101 14 [1,5,10,0,3,0,8,4,13,11,7,2] [] Required := by
  refine splitGap ?_ step419352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419353⟩, True.intro⟩, step419354⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306057 : Forces 13 101 13 [1,5,10,0,3,0,8,4,0,11,7,2] [] Required := by
  refine splitGap ?_ step378862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step378863⟩, True.intro⟩, step378864⟩, True.intro⟩, True.intro⟩, step378865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213336 : Forces 13 101 12 [1,5,10,0,3,0,8,4,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step306057
  decide +kernel

theorem step136592 : Forces 13 101 11 [1,5,10,0,3,0,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step213332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step213333⟩, True.intro⟩, step213334⟩, True.intro⟩, True.intro⟩, step213335⟩, step213336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213337 : Forces 13 101 12 [1,5,0,10,3,0,8,4,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step213338 : Forces 13 101 12 [1,5,11,10,3,0,8,4,0,0,7,2] [] Required := by
  refine priced 7 [(1,p 0x1964a4a04a4e4483143188)] ?_
  decide +kernel

theorem step213339 : Forces 13 101 12 [1,5,0,10,3,11,8,4,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step213340 : Forces 13 101 12 [1,5,0,10,3,0,8,4,11,0,7,2] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520528e4c9314418834518828c2),(4,p 0xc98a48c520528e44831439882c518828c2),(2,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step419355 : Forces 13 101 15 [1,5,0,10,3,0,8,4,0,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step419356 : Forces 13 101 15 [1,5,14,10,3,0,8,4,0,11,7,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438987 : Forces 13 101 16 [1,5,0,10,3,14,8,4,0,11,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438988 : Forces 13 101 16 [1,5,15,10,3,14,8,4,0,11,7,2] [] Required := by
  refine collision 1 3 9 12 20 ?_
  decide +kernel

theorem step438989 : Forces 13 101 16 [1,5,0,10,3,14,8,4,15,11,7,2] [] Required := by
  refine collision 3 7 8 12 35 ?_
  decide +kernel

theorem step419357 : Forces 13 101 15 [1,5,0,10,3,14,8,4,0,11,7,2] [] Required := by
  refine splitGap ?_ step438987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419358 : Forces 13 101 15 [1,5,0,10,3,0,8,4,14,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step378866 : Forces 13 101 14 [1,5,0,10,3,0,8,4,0,11,7,2] [] Required := by
  refine splitGap ?_ step419355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419356⟩, True.intro⟩, True.intro⟩, step419357⟩, True.intro⟩, True.intro⟩, step419358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step306058 : Forces 13 101 13 [1,5,0,10,3,0,8,4,0,11,7,2] [] Required := by
  refine advance 3 5 ?_ step378866
  decide +kernel

theorem step213341 : Forces 13 101 12 [1,5,0,10,3,0,8,4,0,11,7,2] [] Required := by
  refine advance 6 8 ?_ step306058
  decide +kernel

theorem step136593 : Forces 13 101 11 [1,5,0,10,3,0,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step213337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213338⟩, True.intro⟩, True.intro⟩, step213339⟩, True.intro⟩, True.intro⟩, step213340⟩, step213341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136594 : Forces 13 101 11 [1,5,0,0,3,10,8,4,0,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0524e25261292913c618830c2),(1072,p 0x655252812938d1c318818c2),(714,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step136595 : Forces 13 101 11 [1,5,0,0,3,0,8,4,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step213342 : Forces 13 101 12 [1,5,0,0,3,0,8,4,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213343 : Forces 13 101 12 [1,5,11,0,3,0,8,4,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step378867 : Forces 13 101 14 [1,5,0,11,3,0,8,4,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step378868 : Forces 13 101 14 [1,5,13,11,3,0,8,4,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step438990 : Forces 13 101 16 [1,5,0,11,3,13,8,4,0,10,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438991 : Forces 13 101 16 [1,5,15,11,3,13,8,4,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step438992 : Forces 13 101 16 [1,5,0,11,3,13,8,4,15,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step419359 : Forces 13 101 15 [1,5,0,11,3,13,8,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step438990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378869 : Forces 13 101 14 [1,5,0,11,3,13,8,4,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step419359
  decide +kernel

theorem step378870 : Forces 13 101 14 [1,5,0,11,3,0,8,4,13,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step306059 : Forces 13 101 13 [1,5,0,11,3,0,8,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step378867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378868⟩, True.intro⟩, True.intro⟩, step378869⟩, True.intro⟩, True.intro⟩, step378870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213344 : Forces 13 101 12 [1,5,0,11,3,0,8,4,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step306059
  decide +kernel

theorem step213345 : Forces 13 101 12 [1,5,0,0,3,11,8,4,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step213346 : Forces 13 101 12 [1,5,0,0,3,0,8,4,11,10,7,2] [] Required := by
  refine priced 10001 [(222,p 0x992629134518828c2),(667,p 0x99262912c518828c2)] ?_
  decide +kernel

theorem step136596 : Forces 13 101 11 [1,5,0,0,3,0,8,4,0,10,7,2] [] Required := by
  refine splitGap ?_ step213342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213343⟩, step213344⟩, True.intro⟩, step213345⟩, True.intro⟩, True.intro⟩, step213346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76487 : Forces 13 101 10 [1,5,0,0,3,0,8,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step136591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136592⟩, step136593⟩, True.intro⟩, step136594⟩, True.intro⟩, True.intro⟩, step136595⟩, step136596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36064 : Forces 13 101 9 [1,5,0,0,3,0,8,4,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step76487
  decide +kernel

theorem step36065 : Forces 13 101 9 [1,5,0,0,3,0,0,4,8,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a992628d34518828c2),(527,p 0x326292314826992628d2c518828c2)] ?_
  decide +kernel

theorem step136597 : Forces 13 101 11 [1,5,0,0,3,0,0,4,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step136598 : Forces 13 101 11 [1,5,10,0,3,0,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step213347 : Forces 13 101 12 [1,5,0,10,3,0,0,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step213348 : Forces 13 101 12 [1,5,11,10,3,0,0,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step306060 : Forces 13 101 13 [1,5,0,10,3,11,0,4,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step306061 : Forces 13 101 13 [1,5,12,10,3,11,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450687 : Forces 13 101 19 [1,5,0,10,3,11,12,4,0,8,7,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450688 : Forces 13 101 19 [1,5,18,10,3,11,12,4,0,8,7,2] [] Required := by
  refine collision 1 3 5 7 23 ?_
  decide +kernel

theorem step450689 : Forces 13 101 19 [1,5,0,10,3,11,12,4,18,8,7,2] [] Required := by
  refine collision 4 7 8 10 26 ?_
  decide +kernel

theorem step449954 : Forces 13 101 18 [1,5,0,10,3,11,12,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step450687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446930 : Forces 13 101 17 [1,5,0,10,3,11,12,4,0,8,7,2] [] Required := by
  refine advance 9 12 ?_ step449954
  decide +kernel

theorem step438993 : Forces 13 101 16 [1,5,0,10,3,11,12,4,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step446930
  decide +kernel

theorem step419360 : Forces 13 101 15 [1,5,0,10,3,11,12,4,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step438993
  decide +kernel

theorem step378871 : Forces 13 101 14 [1,5,0,10,3,11,12,4,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step419360
  decide +kernel

theorem step306062 : Forces 13 101 13 [1,5,0,10,3,11,12,4,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step378871
  decide +kernel

theorem step306063 : Forces 13 101 13 [1,5,0,10,3,11,0,4,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step213349 : Forces 13 101 12 [1,5,0,10,3,11,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step306060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306062⟩, True.intro⟩, step306063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213350 : Forces 13 101 12 [1,5,0,10,3,0,11,4,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step213351 : Forces 13 101 12 [1,5,0,10,3,0,0,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136599 : Forces 13 101 11 [1,5,0,10,3,0,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step213347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213348⟩, True.intro⟩, True.intro⟩, step213349⟩, step213350⟩, True.intro⟩, step213351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213352 : Forces 13 101 12 [1,5,0,0,3,10,0,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step213353 : Forces 13 101 12 [1,5,11,0,3,10,0,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step306064 : Forces 13 101 13 [1,5,0,11,3,10,0,4,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step306065 : Forces 13 101 13 [1,5,12,11,3,10,0,4,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step450690 : Forces 13 101 19 [1,5,0,11,3,10,12,4,0,8,7,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450691 : Forces 13 101 19 [1,5,18,11,3,10,12,4,0,8,7,2] [] Required := by
  refine collision 2 4 4 8 29 ?_
  decide +kernel

theorem step450692 : Forces 13 101 19 [1,5,0,11,3,10,12,4,18,8,7,2] [] Required := by
  refine collision 5 8 8 10 26 ?_
  decide +kernel

theorem step449955 : Forces 13 101 18 [1,5,0,11,3,10,12,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step450690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446931 : Forces 13 101 17 [1,5,0,11,3,10,12,4,0,8,7,2] [] Required := by
  refine advance 9 12 ?_ step449955
  decide +kernel

theorem step438994 : Forces 13 101 16 [1,5,0,11,3,10,12,4,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step446931
  decide +kernel

theorem step419361 : Forces 13 101 15 [1,5,0,11,3,10,12,4,0,8,7,2] [] Required := by
  refine advance 9 11 ?_ step438994
  decide +kernel

theorem step378872 : Forces 13 101 14 [1,5,0,11,3,10,12,4,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step419361
  decide +kernel

theorem step306066 : Forces 13 101 13 [1,5,0,11,3,10,12,4,0,8,7,2] [] Required := by
  refine advance 4 6 ?_ step378872
  decide +kernel

theorem step306067 : Forces 13 101 13 [1,5,0,11,3,10,0,4,12,8,7,2] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step213354 : Forces 13 101 12 [1,5,0,11,3,10,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step306064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step306065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step306066⟩, True.intro⟩, step306067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213355 : Forces 13 101 12 [1,5,0,0,3,10,11,4,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step213356 : Forces 13 101 12 [1,5,0,0,3,10,0,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136600 : Forces 13 101 11 [1,5,0,0,3,10,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step213352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213353⟩, step213354⟩, True.intro⟩, True.intro⟩, step213355⟩, True.intro⟩, step213356⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step213357 : Forces 13 101 12 [1,5,0,0,3,0,10,4,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step213358 : Forces 13 101 12 [1,5,11,0,3,0,10,4,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step213359 : Forces 13 101 12 [1,5,0,11,3,0,10,4,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step213360 : Forces 13 101 12 [1,5,0,0,3,11,10,4,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step213361 : Forces 13 101 12 [1,5,0,0,3,0,10,4,11,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step136601 : Forces 13 101 11 [1,5,0,0,3,0,10,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step213357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step213358⟩, step213359⟩, True.intro⟩, step213360⟩, True.intro⟩, True.intro⟩, step213361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136602 : Forces 13 101 11 [1,5,0,0,3,0,0,4,10,8,7,2] [] Required := by
  refine priced 7 [(1,p 0x26890628d2c418820c2)] ?_
  decide +kernel

theorem step76488 : Forces 13 101 10 [1,5,0,0,3,0,0,4,0,8,7,2] [] Required := by
  refine splitGap ?_ step136597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136598⟩, step136599⟩, True.intro⟩, step136600⟩, step136601⟩, True.intro⟩, step136602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36066 : Forces 13 101 9 [1,5,0,0,3,0,0,4,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step76488
  decide +kernel

theorem step16125 : Forces 13 101 8 [1,5,0,0,3,0,0,4,0,0,7,2] [] Required := by
  refine splitGap ?_ step36060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36061⟩, step36062⟩, True.intro⟩, step36063⟩, step36064⟩, True.intro⟩, step36065⟩, step36066⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
