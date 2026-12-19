import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step70938 : Forces 13 101 10 [1,3,0,7,0,0,0,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step70939 : Forces 13 101 10 [1,3,9,7,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step128754 : Forces 13 101 11 [1,3,0,7,9,0,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step128755 : Forces 13 101 11 [1,3,10,7,9,0,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step203150 : Forces 13 101 12 [1,3,0,7,9,10,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step203151 : Forces 13 101 12 [1,3,11,7,9,10,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step203152 : Forces 13 101 12 [1,3,0,7,9,10,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step203153 : Forces 13 101 12 [1,3,0,7,9,10,0,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step203154 : Forces 13 101 12 [1,3,0,7,9,10,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step128756 : Forces 13 101 11 [1,3,0,7,9,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203152⟩, True.intro⟩, step203153⟩, step203154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203155 : Forces 13 101 12 [1,3,0,7,9,0,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step203156 : Forces 13 101 12 [1,3,11,7,9,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293883 : Forces 13 101 13 [1,3,0,7,9,11,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293884 : Forces 13 101 13 [1,3,12,7,9,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293885 : Forces 13 101 13 [1,3,0,7,9,11,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step293886 : Forces 13 101 13 [1,3,0,7,9,11,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step203157 : Forces 13 101 12 [1,3,0,7,9,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step293883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293885⟩, step293886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203158 : Forces 13 101 12 [1,3,0,7,9,0,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step293887 : Forces 13 101 13 [1,3,0,7,9,0,10,5,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293888 : Forces 13 101 13 [1,3,12,7,9,0,10,5,0,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step372247 : Forces 13 101 14 [1,3,0,7,9,12,10,5,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step372248 : Forces 13 101 14 [1,3,13,7,9,12,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step372249 : Forces 13 101 14 [1,3,0,7,9,12,10,5,13,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step293889 : Forces 13 101 13 [1,3,0,7,9,12,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step372247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293890 : Forces 13 101 13 [1,3,0,7,9,0,10,5,12,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step203159 : Forces 13 101 12 [1,3,0,7,9,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step293887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293888⟩, True.intro⟩, True.intro⟩, step293889⟩, True.intro⟩, True.intro⟩, step293890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128757 : Forces 13 101 11 [1,3,0,7,9,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203156⟩, True.intro⟩, True.intro⟩, step203157⟩, True.intro⟩, True.intro⟩, step203158⟩, step203159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203160 : Forces 13 101 12 [1,3,0,7,9,0,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203161 : Forces 13 101 12 [1,3,11,7,9,0,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293891 : Forces 13 101 13 [1,3,0,7,9,11,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293892 : Forces 13 101 13 [1,3,12,7,9,11,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293893 : Forces 13 101 13 [1,3,0,7,9,11,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step293894 : Forces 13 101 13 [1,3,0,7,9,11,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step203162 : Forces 13 101 12 [1,3,0,7,9,11,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step293891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293893⟩, True.intro⟩, True.intro⟩, step293894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203163 : Forces 13 101 12 [1,3,0,7,9,0,11,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step293895 : Forces 13 101 13 [1,3,0,7,9,0,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step293896 : Forces 13 101 13 [1,3,12,7,9,0,0,5,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293897 : Forces 13 101 13 [1,3,0,7,9,12,0,5,10,11,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step293898 : Forces 13 101 13 [1,3,0,7,9,0,12,5,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step203164 : Forces 13 101 12 [1,3,0,7,9,0,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step293895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293896⟩, True.intro⟩, True.intro⟩, step293897⟩, step293898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128758 : Forces 13 101 11 [1,3,0,7,9,0,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203161⟩, True.intro⟩, True.intro⟩, step203162⟩, step203163⟩, True.intro⟩, True.intro⟩, step203164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128759 : Forces 13 101 11 [1,3,0,7,9,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step70940 : Forces 13 101 10 [1,3,0,7,9,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128755⟩, True.intro⟩, True.intro⟩, step128756⟩, step128757⟩, True.intro⟩, step128758⟩, step128759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128760 : Forces 13 101 11 [1,3,0,7,0,9,0,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step128761 : Forces 13 101 11 [1,3,10,7,0,9,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step203165 : Forces 13 101 12 [1,3,0,7,10,9,0,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step203166 : Forces 13 101 12 [1,3,11,7,10,9,0,5,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step293899 : Forces 13 101 13 [1,3,0,7,10,9,11,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293900 : Forces 13 101 13 [1,3,12,7,10,9,11,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step293901 : Forces 13 101 13 [1,3,0,7,10,9,11,5,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step293902 : Forces 13 101 13 [1,3,0,7,10,9,11,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step203167 : Forces 13 101 12 [1,3,0,7,10,9,11,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step293899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293901⟩, step293902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293903 : Forces 13 101 13 [1,3,0,7,10,9,0,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293904 : Forces 13 101 13 [1,3,12,7,10,9,0,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293905 : Forces 13 101 13 [1,3,0,7,10,9,12,5,11,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step372250 : Forces 13 101 14 [1,3,0,7,10,9,0,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step372251 : Forces 13 101 14 [1,3,13,7,10,9,0,5,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step372252 : Forces 13 101 14 [1,3,0,7,10,9,13,5,11,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step293906 : Forces 13 101 13 [1,3,0,7,10,9,0,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step372250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203168 : Forces 13 101 12 [1,3,0,7,10,9,0,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step293903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293905⟩, True.intro⟩, True.intro⟩, step293906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203169 : Forces 13 101 12 [1,3,0,7,10,9,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step128762 : Forces 13 101 11 [1,3,0,7,10,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203167⟩, True.intro⟩, step203168⟩, step203169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203170 : Forces 13 101 12 [1,3,0,7,0,9,10,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step203171 : Forces 13 101 12 [1,3,11,7,0,9,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293907 : Forces 13 101 13 [1,3,0,7,11,9,10,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293908 : Forces 13 101 13 [1,3,12,7,11,9,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293909 : Forces 13 101 13 [1,3,0,7,11,9,10,5,12,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step293910 : Forces 13 101 13 [1,3,0,7,11,9,10,5,0,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step203172 : Forces 13 101 12 [1,3,0,7,11,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step293907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293909⟩, step293910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293911 : Forces 13 101 13 [1,3,0,7,0,9,10,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293912 : Forces 13 101 13 [1,3,12,7,0,9,10,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293913 : Forces 13 101 13 [1,3,0,7,12,9,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step372253 : Forces 13 101 14 [1,3,0,7,0,9,10,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step372254 : Forces 13 101 14 [1,3,13,7,0,9,10,5,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step372255 : Forces 13 101 14 [1,3,0,7,13,9,10,5,11,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step293914 : Forces 13 101 13 [1,3,0,7,0,9,10,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step372253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372254⟩, True.intro⟩, step372255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203173 : Forces 13 101 12 [1,3,0,7,0,9,10,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step293911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293912⟩, True.intro⟩, step293913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203174 : Forces 13 101 12 [1,3,0,7,0,9,10,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128763 : Forces 13 101 11 [1,3,0,7,0,9,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203171⟩, True.intro⟩, step203172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203173⟩, step203174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203175 : Forces 13 101 12 [1,3,0,7,0,9,0,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203176 : Forces 13 101 12 [1,3,11,7,0,9,0,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293915 : Forces 13 101 13 [1,3,0,7,11,9,0,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293916 : Forces 13 101 13 [1,3,12,7,11,9,0,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293917 : Forces 13 101 13 [1,3,0,7,11,9,12,5,10,0,6,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step293918 : Forces 13 101 13 [1,3,0,7,11,9,0,5,10,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step203177 : Forces 13 101 12 [1,3,0,7,11,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step293915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293917⟩, True.intro⟩, True.intro⟩, step293918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293919 : Forces 13 101 13 [1,3,0,7,0,9,11,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293920 : Forces 13 101 13 [1,3,12,7,0,9,11,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372256 : Forces 13 101 14 [1,3,0,7,12,9,11,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372257 : Forces 13 101 14 [1,3,13,7,12,9,11,5,10,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372258 : Forces 13 101 14 [1,3,0,7,12,9,11,5,10,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step293921 : Forces 13 101 13 [1,3,0,7,12,9,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293922 : Forces 13 101 13 [1,3,0,7,0,9,11,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step203178 : Forces 13 101 12 [1,3,0,7,0,9,11,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step293919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293920⟩, True.intro⟩, step293921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293923 : Forces 13 101 13 [1,3,0,7,0,9,0,5,10,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293924 : Forces 13 101 13 [1,3,12,7,0,9,0,5,10,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293925 : Forces 13 101 13 [1,3,0,7,12,9,0,5,10,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293926 : Forces 13 101 13 [1,3,0,7,0,9,12,5,10,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step203179 : Forces 13 101 12 [1,3,0,7,0,9,0,5,10,11,6,2] [] Required := by
  refine splitGap ?_ step293923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293924⟩, True.intro⟩, step293925⟩, True.intro⟩, step293926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128764 : Forces 13 101 11 [1,3,0,7,0,9,0,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203176⟩, True.intro⟩, step203177⟩, True.intro⟩, step203178⟩, True.intro⟩, True.intro⟩, step203179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203180 : Forces 13 101 12 [1,3,0,7,0,9,0,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203181 : Forces 13 101 12 [1,3,11,7,0,9,0,5,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step203182 : Forces 13 101 12 [1,3,0,7,11,9,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step203183 : Forces 13 101 12 [1,3,0,7,0,9,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step203184 : Forces 13 101 12 [1,3,0,7,0,9,0,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128765 : Forces 13 101 11 [1,3,0,7,0,9,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step203180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203181⟩, True.intro⟩, step203182⟩, True.intro⟩, step203183⟩, True.intro⟩, step203184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70941 : Forces 13 101 10 [1,3,0,7,0,9,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128761⟩, True.intro⟩, step128762⟩, True.intro⟩, step128763⟩, True.intro⟩, step128764⟩, step128765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128766 : Forces 13 101 11 [1,3,0,7,0,0,9,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step128767 : Forces 13 101 11 [1,3,10,7,0,0,9,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step203185 : Forces 13 101 12 [1,3,0,7,10,0,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step203186 : Forces 13 101 12 [1,3,11,7,10,0,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step293927 : Forces 13 101 13 [1,3,0,7,10,11,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293928 : Forces 13 101 13 [1,3,12,7,10,11,9,5,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0xca64a50),(1,p 0xaa64a50)] ?_
  decide +kernel

theorem step293929 : Forces 13 101 13 [1,3,0,7,10,11,9,5,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step293930 : Forces 13 101 13 [1,3,0,7,10,11,9,5,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step203187 : Forces 13 101 12 [1,3,0,7,10,11,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step293927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293929⟩, step293930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293931 : Forces 13 101 13 [1,3,0,7,10,0,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293932 : Forces 13 101 13 [1,3,12,7,10,0,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step372259 : Forces 13 101 14 [1,3,0,7,10,12,9,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372260 : Forces 13 101 14 [1,3,13,7,10,12,9,5,11,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step372261 : Forces 13 101 14 [1,3,0,7,10,12,9,5,11,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step293933 : Forces 13 101 13 [1,3,0,7,10,12,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step372259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372262 : Forces 13 101 14 [1,3,0,7,10,0,9,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372263 : Forces 13 101 14 [1,3,13,7,10,0,9,5,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step372264 : Forces 13 101 14 [1,3,0,7,10,13,9,5,11,12,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step293934 : Forces 13 101 13 [1,3,0,7,10,0,9,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step372262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372263⟩, True.intro⟩, True.intro⟩, step372264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203188 : Forces 13 101 12 [1,3,0,7,10,0,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step293931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293932⟩, True.intro⟩, True.intro⟩, step293933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203189 : Forces 13 101 12 [1,3,0,7,10,0,9,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step128768 : Forces 13 101 11 [1,3,0,7,10,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203186⟩, True.intro⟩, True.intro⟩, step203187⟩, True.intro⟩, True.intro⟩, step203188⟩, step203189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203190 : Forces 13 101 12 [1,3,0,7,0,10,9,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step203191 : Forces 13 101 12 [1,3,11,7,0,10,9,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step293935 : Forces 13 101 13 [1,3,0,7,11,10,9,5,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293936 : Forces 13 101 13 [1,3,12,7,11,10,9,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step372265 : Forces 13 101 14 [1,3,0,7,11,10,9,5,12,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372266 : Forces 13 101 14 [1,3,13,7,11,10,9,5,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step372267 : Forces 13 101 14 [1,3,0,7,11,10,9,5,12,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step293937 : Forces 13 101 13 [1,3,0,7,11,10,9,5,12,0,6,2] [] Required := by
  refine splitGap ?_ step372265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293938 : Forces 13 101 13 [1,3,0,7,11,10,9,5,0,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203192 : Forces 13 101 12 [1,3,0,7,11,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step293935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293937⟩, step293938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293939 : Forces 13 101 13 [1,3,0,7,0,10,9,5,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293940 : Forces 13 101 13 [1,3,12,7,0,10,9,5,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293941 : Forces 13 101 13 [1,3,0,7,12,10,9,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step372268 : Forces 13 101 14 [1,3,0,7,0,10,9,5,11,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step372269 : Forces 13 101 14 [1,3,13,7,0,10,9,5,11,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step372270 : Forces 13 101 14 [1,3,0,7,13,10,9,5,11,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step293942 : Forces 13 101 13 [1,3,0,7,0,10,9,5,11,12,6,2] [] Required := by
  refine splitGap ?_ step372268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372269⟩, True.intro⟩, step372270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203193 : Forces 13 101 12 [1,3,0,7,0,10,9,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step293939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293940⟩, True.intro⟩, step293941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203194 : Forces 13 101 12 [1,3,0,7,0,10,9,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step128769 : Forces 13 101 11 [1,3,0,7,0,10,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step203190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203191⟩, True.intro⟩, step203192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203193⟩, step203194⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203195 : Forces 13 101 12 [1,3,0,7,0,0,9,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203196 : Forces 13 101 12 [1,3,11,7,0,0,9,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293943 : Forces 13 101 13 [1,3,0,7,11,0,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293944 : Forces 13 101 13 [1,3,12,7,11,0,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372271 : Forces 13 101 14 [1,3,0,7,11,12,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372272 : Forces 13 101 14 [1,3,13,7,11,12,9,5,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step372273 : Forces 13 101 14 [1,3,0,7,11,12,9,5,10,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step293945 : Forces 13 101 13 [1,3,0,7,11,12,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293946 : Forces 13 101 13 [1,3,0,7,11,0,9,5,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203197 : Forces 13 101 12 [1,3,0,7,11,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step293943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293944⟩, True.intro⟩, True.intro⟩, step293945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293947 : Forces 13 101 13 [1,3,0,7,0,11,9,5,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293948 : Forces 13 101 13 [1,3,12,7,0,11,9,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step372274 : Forces 13 101 14 [1,3,0,7,12,11,9,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372275 : Forces 13 101 14 [1,3,13,7,12,11,9,5,10,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step372276 : Forces 13 101 14 [1,3,0,7,12,11,9,5,10,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step293949 : Forces 13 101 13 [1,3,0,7,12,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step372274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293950 : Forces 13 101 13 [1,3,0,7,0,11,9,5,10,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step203198 : Forces 13 101 12 [1,3,0,7,0,11,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step293947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293948⟩, True.intro⟩, step293949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203199 : Forces 13 101 12 [1,3,0,7,0,0,9,5,10,11,6,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step128770 : Forces 13 101 11 [1,3,0,7,0,0,9,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step203195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203196⟩, True.intro⟩, step203197⟩, step203198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203200 : Forces 13 101 12 [1,3,0,7,0,0,9,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step203201 : Forces 13 101 12 [1,3,11,7,0,0,9,5,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step203202 : Forces 13 101 12 [1,3,0,7,11,0,9,5,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step293951 : Forces 13 101 13 [1,3,0,7,0,11,9,5,0,10,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293952 : Forces 13 101 13 [1,3,12,7,0,11,9,5,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step372277 : Forces 13 101 14 [1,3,0,7,12,11,9,5,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step372278 : Forces 13 101 14 [1,3,13,7,12,11,9,5,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step372279 : Forces 13 101 14 [1,3,0,7,12,11,9,5,13,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step293953 : Forces 13 101 13 [1,3,0,7,12,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step372277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372280 : Forces 13 101 14 [1,3,0,7,0,11,9,5,12,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step372281 : Forces 13 101 14 [1,3,13,7,0,11,9,5,12,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step372282 : Forces 13 101 14 [1,3,0,7,13,11,9,5,12,10,6,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step293954 : Forces 13 101 13 [1,3,0,7,0,11,9,5,12,10,6,2] [] Required := by
  refine splitGap ?_ step372280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372281⟩, True.intro⟩, step372282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203203 : Forces 13 101 12 [1,3,0,7,0,11,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step293951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293952⟩, True.intro⟩, step293953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203204 : Forces 13 101 12 [1,3,0,7,0,0,9,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step128771 : Forces 13 101 11 [1,3,0,7,0,0,9,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step203200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203201⟩, True.intro⟩, step203202⟩, step203203⟩, True.intro⟩, True.intro⟩, step203204⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70942 : Forces 13 101 10 [1,3,0,7,0,0,9,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step128766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128767⟩, True.intro⟩, step128768⟩, step128769⟩, True.intro⟩, True.intro⟩, step128770⟩, step128771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128772 : Forces 13 101 11 [1,3,0,7,0,0,0,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step128773 : Forces 13 101 11 [1,3,10,7,0,0,0,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step203205 : Forces 13 101 12 [1,3,0,7,10,0,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step203206 : Forces 13 101 12 [1,3,11,7,10,0,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step293955 : Forces 13 101 13 [1,3,0,7,10,11,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372283 : Forces 13 101 14 [1,3,12,7,10,11,0,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step372284 : Forces 13 101 14 [1,3,12,7,10,11,13,5,9,0,6,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step372285 : Forces 13 101 14 [1,3,12,7,10,11,0,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step293956 : Forces 13 101 13 [1,3,12,7,10,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372284⟩, True.intro⟩, True.intro⟩, step372285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293957 : Forces 13 101 13 [1,3,0,7,10,11,12,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step293958 : Forces 13 101 13 [1,3,0,7,10,11,0,5,9,12,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step203207 : Forces 13 101 12 [1,3,0,7,10,11,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step293955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293957⟩, True.intro⟩, True.intro⟩, step293958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293959 : Forces 13 101 13 [1,3,0,7,10,0,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293960 : Forces 13 101 13 [1,3,12,7,10,0,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step372286 : Forces 13 101 14 [1,3,0,7,10,12,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372287 : Forces 13 101 14 [1,3,13,7,10,12,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372288 : Forces 13 101 14 [1,3,0,7,10,12,11,5,9,13,6,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step293961 : Forces 13 101 13 [1,3,0,7,10,12,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372287⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372289 : Forces 13 101 14 [1,3,0,7,10,0,11,5,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step372290 : Forces 13 101 14 [1,3,13,7,10,0,11,5,9,12,6,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step372291 : Forces 13 101 14 [1,3,0,7,10,13,11,5,9,12,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step293962 : Forces 13 101 13 [1,3,0,7,10,0,11,5,9,12,6,2] [] Required := by
  refine splitGap ?_ step372289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372290⟩, True.intro⟩, True.intro⟩, step372291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203208 : Forces 13 101 12 [1,3,0,7,10,0,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step293959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293960⟩, True.intro⟩, True.intro⟩, step293961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203209 : Forces 13 101 12 [1,3,0,7,10,0,0,5,9,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step128774 : Forces 13 101 11 [1,3,0,7,10,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203206⟩, True.intro⟩, True.intro⟩, step203207⟩, step203208⟩, True.intro⟩, True.intro⟩, step203209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203210 : Forces 13 101 12 [1,3,0,7,0,10,0,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203211 : Forces 13 101 12 [1,3,11,7,0,10,0,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step293963 : Forces 13 101 13 [1,3,0,7,11,10,0,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372292 : Forces 13 101 14 [1,3,12,7,11,10,0,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step372293 : Forces 13 101 14 [1,3,12,7,11,10,13,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step372294 : Forces 13 101 14 [1,3,12,7,11,10,0,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step293964 : Forces 13 101 13 [1,3,12,7,11,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372293⟩, True.intro⟩, True.intro⟩, step372294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372295 : Forces 13 101 14 [1,3,0,7,11,10,12,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372296 : Forces 13 101 14 [1,3,13,7,11,10,12,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step372297 : Forces 13 101 14 [1,3,0,7,11,10,12,5,9,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step293965 : Forces 13 101 13 [1,3,0,7,11,10,12,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293966 : Forces 13 101 13 [1,3,0,7,11,10,0,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203212 : Forces 13 101 12 [1,3,0,7,11,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step293963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293965⟩, True.intro⟩, True.intro⟩, step293966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293967 : Forces 13 101 13 [1,3,0,7,0,10,11,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293968 : Forces 13 101 13 [1,3,12,7,0,10,11,5,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step372298 : Forces 13 101 14 [1,3,0,7,12,10,11,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372299 : Forces 13 101 14 [1,3,13,7,12,10,11,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step372300 : Forces 13 101 14 [1,3,0,7,12,10,11,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step293969 : Forces 13 101 13 [1,3,0,7,12,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293970 : Forces 13 101 13 [1,3,0,7,0,10,11,5,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step203213 : Forces 13 101 12 [1,3,0,7,0,10,11,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step293967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293968⟩, True.intro⟩, step293969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293971 : Forces 13 101 13 [1,3,0,7,0,10,0,5,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293972 : Forces 13 101 13 [1,3,12,7,0,10,0,5,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step293973 : Forces 13 101 13 [1,3,0,7,12,10,0,5,9,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step293974 : Forces 13 101 13 [1,3,0,7,0,10,12,5,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step203214 : Forces 13 101 12 [1,3,0,7,0,10,0,5,9,11,6,2] [] Required := by
  refine splitGap ?_ step293971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293972⟩, True.intro⟩, step293973⟩, True.intro⟩, step293974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128775 : Forces 13 101 11 [1,3,0,7,0,10,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203211⟩, True.intro⟩, step203212⟩, True.intro⟩, step203213⟩, True.intro⟩, True.intro⟩, step203214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203215 : Forces 13 101 12 [1,3,0,7,0,0,10,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step203216 : Forces 13 101 12 [1,3,11,7,0,0,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step293975 : Forces 13 101 13 [1,3,0,7,11,0,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293976 : Forces 13 101 13 [1,3,12,7,11,0,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372301 : Forces 13 101 14 [1,3,0,7,11,12,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372302 : Forces 13 101 14 [1,3,13,7,11,12,10,5,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step372303 : Forces 13 101 14 [1,3,0,7,11,12,10,5,9,13,6,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step293977 : Forces 13 101 13 [1,3,0,7,11,12,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293978 : Forces 13 101 13 [1,3,0,7,11,0,10,5,9,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step203217 : Forces 13 101 12 [1,3,0,7,11,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step293975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293976⟩, True.intro⟩, True.intro⟩, step293977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293979 : Forces 13 101 13 [1,3,0,7,0,11,10,5,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step293980 : Forces 13 101 13 [1,3,12,7,0,11,10,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372304 : Forces 13 101 14 [1,3,0,7,12,11,10,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step372305 : Forces 13 101 14 [1,3,13,7,12,11,10,5,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step372306 : Forces 13 101 14 [1,3,0,7,12,11,10,5,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step293981 : Forces 13 101 13 [1,3,0,7,12,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step372304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293982 : Forces 13 101 13 [1,3,0,7,0,11,10,5,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step203218 : Forces 13 101 12 [1,3,0,7,0,11,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step293979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293980⟩, True.intro⟩, step293981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203219 : Forces 13 101 12 [1,3,0,7,0,0,10,5,9,11,6,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step128776 : Forces 13 101 11 [1,3,0,7,0,0,10,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step203215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203216⟩, True.intro⟩, step203217⟩, step203218⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128777 : Forces 13 101 11 [1,3,0,7,0,0,0,5,9,10,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a)] ?_
  decide +kernel

theorem step70943 : Forces 13 101 10 [1,3,0,7,0,0,0,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step128772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128773⟩, True.intro⟩, step128774⟩, step128775⟩, step128776⟩, True.intro⟩, True.intro⟩, step128777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128778 : Forces 13 101 11 [1,3,0,7,0,0,0,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step128779 : Forces 13 101 11 [1,3,10,7,0,0,0,5,0,9,6,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step128780 : Forces 13 101 11 [1,3,0,7,10,0,0,5,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step203220 : Forces 13 101 12 [1,3,0,7,0,10,0,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203221 : Forces 13 101 12 [1,3,11,7,0,10,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step293983 : Forces 13 101 13 [1,3,0,7,11,10,0,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293984 : Forces 13 101 13 [1,3,12,7,11,10,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step293985 : Forces 13 101 13 [1,3,0,7,11,10,12,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step293986 : Forces 13 101 13 [1,3,0,7,11,10,0,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step203222 : Forces 13 101 12 [1,3,0,7,11,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step293983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293985⟩, True.intro⟩, step293986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293987 : Forces 13 101 13 [1,3,0,7,0,10,11,5,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293988 : Forces 13 101 13 [1,3,12,7,0,10,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step372307 : Forces 13 101 14 [1,3,0,7,12,10,11,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step372308 : Forces 13 101 14 [1,3,13,7,12,10,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step372309 : Forces 13 101 14 [1,3,0,7,12,10,11,5,13,9,6,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step293989 : Forces 13 101 13 [1,3,0,7,12,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step372307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372309⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293990 : Forces 13 101 13 [1,3,0,7,0,10,11,5,12,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step203223 : Forces 13 101 12 [1,3,0,7,0,10,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step293987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293988⟩, True.intro⟩, step293989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293991 : Forces 13 101 13 [1,3,0,7,0,10,0,5,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step293992 : Forces 13 101 13 [1,3,12,7,0,10,0,5,11,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step372310 : Forces 13 101 14 [1,3,0,7,12,10,0,5,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step372311 : Forces 13 101 14 [1,3,13,7,12,10,0,5,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step372312 : Forces 13 101 14 [1,3,0,7,12,10,13,5,11,9,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step293993 : Forces 13 101 13 [1,3,0,7,12,10,0,5,11,9,6,2] [] Required := by
  refine splitGap ?_ step372310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293994 : Forces 13 101 13 [1,3,0,7,0,10,12,5,11,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step203224 : Forces 13 101 12 [1,3,0,7,0,10,0,5,11,9,6,2] [] Required := by
  refine splitGap ?_ step293991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293992⟩, True.intro⟩, step293993⟩, True.intro⟩, step293994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128781 : Forces 13 101 11 [1,3,0,7,0,10,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step203220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203221⟩, True.intro⟩, step203222⟩, True.intro⟩, step203223⟩, True.intro⟩, step203224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128782 : Forces 13 101 11 [1,3,0,7,0,0,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step128783 : Forces 13 101 11 [1,3,0,7,0,0,0,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70944 : Forces 13 101 10 [1,3,0,7,0,0,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step128778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128779⟩, True.intro⟩, step128780⟩, step128781⟩, step128782⟩, True.intro⟩, step128783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33056 : Forces 13 101 9 [1,3,0,7,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step70938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70939⟩, True.intro⟩, step70940⟩, step70941⟩, step70942⟩, True.intro⟩, step70943⟩, step70944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14629 : Forces 13 101 8 [1,3,0,7,0,0,0,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step33056
  decide +kernel

end Pure13L101
