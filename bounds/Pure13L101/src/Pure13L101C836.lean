import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step125154 : Forces 13 101 11 [1,3,0,0,5,0,7,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step199120 : Forces 13 101 12 [1,3,10,0,5,0,7,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step199121 : Forces 13 101 12 [1,3,10,11,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step199122 : Forces 13 101 12 [1,3,10,0,5,11,7,0,0,9,6,2] [] Required := by
  refine priced 20 [(1,p 0x655290712830841478c41862083102),(7,p 0x4c84202108),(4,p 0x264210)] ?_
  decide +kernel

theorem step199123 : Forces 13 101 12 [1,3,10,0,5,0,7,11,0,9,6,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step288884 : Forces 13 101 13 [1,3,10,0,5,0,7,0,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step288885 : Forces 13 101 13 [1,3,10,12,5,0,7,0,11,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step288886 : Forces 13 101 13 [1,3,10,0,5,12,7,0,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step445903 : Forces 13 101 17 [1,3,10,0,5,0,7,12,11,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step445904 : Forces 13 101 17 [1,3,10,16,5,0,7,12,11,9,6,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step445905 : Forces 13 101 17 [1,3,10,0,5,16,7,12,11,9,6,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step436359 : Forces 13 101 16 [1,3,10,0,5,0,7,12,11,9,6,2] [] Required := by
  refine splitGap ?_ step445903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445904⟩, True.intro⟩, step445905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step414001 : Forces 13 101 15 [1,3,10,0,5,0,7,12,11,9,6,2] [] Required := by
  refine advance 9 11 ?_ step436359
  decide +kernel

theorem step368711 : Forces 13 101 14 [1,3,10,0,5,0,7,12,11,9,6,2] [] Required := by
  refine advance 0 3 ?_ step414001
  decide +kernel

theorem step288887 : Forces 13 101 13 [1,3,10,0,5,0,7,12,11,9,6,2] [] Required := by
  refine advance 1 3 ?_ step368711
  decide +kernel

theorem step199124 : Forces 13 101 12 [1,3,10,0,5,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step288884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step288885⟩, True.intro⟩, step288886⟩, True.intro⟩, step288887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125155 : Forces 13 101 11 [1,3,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step199120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step199121⟩, True.intro⟩, step199122⟩, True.intro⟩, step199123⟩, step199124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125156 : Forces 13 101 11 [1,3,0,10,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step125157 : Forces 13 101 11 [1,3,0,0,5,10,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step125158 : Forces 13 101 11 [1,3,0,0,5,0,7,10,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step199125 : Forces 13 101 12 [1,3,0,0,5,0,7,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step199126 : Forces 13 101 12 [1,3,11,0,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step288888 : Forces 13 101 13 [1,3,0,11,5,0,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step288889 : Forces 13 101 13 [1,3,12,11,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288890 : Forces 13 101 13 [1,3,0,11,5,12,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step288891 : Forces 13 101 13 [1,3,0,11,5,0,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199127 : Forces 13 101 12 [1,3,0,11,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step288888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288889⟩, True.intro⟩, True.intro⟩, step288890⟩, True.intro⟩, step288891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288892 : Forces 13 101 13 [1,3,0,0,5,11,7,0,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step288893 : Forces 13 101 13 [1,3,12,0,5,11,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288894 : Forces 13 101 13 [1,3,0,12,5,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step288895 : Forces 13 101 13 [1,3,0,0,5,11,7,12,10,9,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step199128 : Forces 13 101 12 [1,3,0,0,5,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step288892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288893⟩, step288894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step288895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step288896 : Forces 13 101 13 [1,3,0,0,5,0,7,11,10,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step288897 : Forces 13 101 13 [1,3,12,0,5,0,7,11,10,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step288898 : Forces 13 101 13 [1,3,0,12,5,0,7,11,10,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step288899 : Forces 13 101 13 [1,3,0,0,5,12,7,11,10,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step199129 : Forces 13 101 12 [1,3,0,0,5,0,7,11,10,9,6,2] [] Required := by
  refine splitGap ?_ step288896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step288897⟩, step288898⟩, True.intro⟩, step288899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125159 : Forces 13 101 11 [1,3,0,0,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step199125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199126⟩, step199127⟩, True.intro⟩, step199128⟩, True.intro⟩, step199129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68535 : Forces 13 101 10 [1,3,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step125154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125155⟩, step125156⟩, True.intro⟩, step125157⟩, True.intro⟩, step125158⟩, step125159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
