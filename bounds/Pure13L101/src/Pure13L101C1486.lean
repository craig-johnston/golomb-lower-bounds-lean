import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40901 : Forces 13 101 9 [1,4,0,0,7,0,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step85034 : Forces 13 101 10 [1,4,8,0,7,0,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step85035 : Forces 13 101 10 [1,4,8,9,7,0,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0baa498a20c41061863083182),(104,p 0x3262d464c4a0baa498a1cc40e61863083182),(48,p 0x3262d464c4a0baa418a1cc40e61863083182),(19,p 0xc98b51931282e89062873103986),(200,p 0xc98b51931282e89062863103186),(200,p 0xc98b51931282a89062863103186),(19,p 0xc98b5192d282a89062863103186),(19,p 0x64c5a8c9694114473143188),(57,p 0x3262d464b4a08a2398a),(38,p 0x3262d464a4a08a2398a),(19,p 0x3262d454a4a08a2318a),(915,p 0xc98b50a4a489e318a)] ?_
  decide +kernel

theorem step146263 : Forces 13 101 11 [1,4,8,0,7,9,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146264 : Forces 13 101 11 [1,4,8,10,7,9,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146265 : Forces 13 101 11 [1,4,8,0,7,9,10,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146266 : Forces 13 101 11 [1,4,8,0,7,9,0,6,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146267 : Forces 13 101 11 [1,4,8,0,7,9,0,6,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85036 : Forces 13 101 10 [1,4,8,0,7,9,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146264⟩, True.intro⟩, True.intro⟩, step146265⟩, True.intro⟩, step146266⟩, True.intro⟩, step146267⟩, True.intro⟩
  decide +kernel

theorem step146268 : Forces 13 101 11 [1,4,8,0,7,0,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146269 : Forces 13 101 11 [1,4,8,10,7,0,9,6,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step224857 : Forces 13 101 12 [1,4,8,0,7,10,9,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224858 : Forces 13 101 12 [1,4,8,11,7,10,9,6,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step224859 : Forces 13 101 12 [1,4,8,0,7,10,9,6,11,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step224860 : Forces 13 101 12 [1,4,8,0,7,10,9,6,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step146270 : Forces 13 101 11 [1,4,8,0,7,10,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224859⟩, True.intro⟩, step224860⟩, True.intro⟩
  decide +kernel

theorem step146271 : Forces 13 101 11 [1,4,8,0,7,0,9,6,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146272 : Forces 13 101 11 [1,4,8,0,7,0,9,6,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85037 : Forces 13 101 10 [1,4,8,0,7,0,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146269⟩, True.intro⟩, step146270⟩, True.intro⟩, True.intro⟩, step146271⟩, True.intro⟩, step146272⟩, True.intro⟩
  decide +kernel

theorem step85038 : Forces 13 101 10 [1,4,8,0,7,0,0,6,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85039 : Forces 13 101 10 [1,4,8,0,7,0,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step40902 : Forces 13 101 9 [1,4,8,0,7,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85035⟩, True.intro⟩, step85036⟩, step85037⟩, True.intro⟩, step85038⟩, True.intro⟩, step85039⟩, True.intro⟩
  decide +kernel

theorem step85040 : Forces 13 101 10 [1,4,0,8,7,0,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step85041 : Forces 13 101 10 [1,4,9,8,7,0,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0baa498a20c41061863083182),(104,p 0x3262d464c4a0baa498a1cc40e61863083182),(48,p 0x3262d464c4a0baa418a1cc40e61863083182),(19,p 0xc98b51931282e89062873103986),(200,p 0xc98b51931282e89062863103186),(200,p 0xc98b51931282a89062863103186),(19,p 0xc98b5192d282a89062863103186),(19,p 0x64c5a8c9694114473143188),(57,p 0x3262d464b4a08a2398a),(38,p 0x3262d464a4a08a2398a),(19,p 0x3262d454a4a08a2318a),(915,p 0xc98b50a4a489e318a)] ?_
  decide +kernel

theorem step146273 : Forces 13 101 11 [1,4,0,8,7,9,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146274 : Forces 13 101 11 [1,4,10,8,7,9,0,6,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step146275 : Forces 13 101 11 [1,4,0,8,7,9,10,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146276 : Forces 13 101 11 [1,4,0,8,7,9,0,6,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step146277 : Forces 13 101 11 [1,4,0,8,7,9,0,6,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step85042 : Forces 13 101 10 [1,4,0,8,7,9,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146275⟩, True.intro⟩, step146276⟩, True.intro⟩, step146277⟩, True.intro⟩
  decide +kernel

theorem step85043 : Forces 13 101 10 [1,4,0,8,7,0,9,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step85044 : Forces 13 101 10 [1,4,0,8,7,0,0,6,9,3,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step146278 : Forces 13 101 11 [1,4,0,8,7,0,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step146279 : Forces 13 101 11 [1,4,10,8,7,0,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387223 : Forces 13 101 14 [1,4,0,8,7,10,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387224 : Forces 13 101 14 [1,4,13,8,7,10,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step448161 : Forces 13 101 17 [1,4,0,8,7,10,13,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448162 : Forces 13 101 17 [1,4,16,8,7,10,13,6,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step448163 : Forces 13 101 17 [1,4,0,8,7,10,13,6,16,3,9,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step441094 : Forces 13 101 16 [1,4,0,8,7,10,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423955 : Forces 13 101 15 [1,4,0,8,7,10,13,6,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441094
  decide +kernel

theorem step387225 : Forces 13 101 14 [1,4,0,8,7,10,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423955
  decide +kernel

theorem step387226 : Forces 13 101 14 [1,4,0,8,7,10,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318173 : Forces 13 101 13 [1,4,0,8,7,10,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387225⟩, True.intro⟩, step387226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224861 : Forces 13 101 12 [1,4,0,8,7,10,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318173
  decide +kernel

theorem step146280 : Forces 13 101 11 [1,4,0,8,7,10,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224861
  decide +kernel

theorem step387227 : Forces 13 101 14 [1,4,0,8,7,0,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step387228 : Forces 13 101 14 [1,4,13,8,7,0,10,6,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step450236 : Forces 13 101 18 [1,4,0,8,7,13,10,6,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450237 : Forces 13 101 18 [1,4,17,8,7,13,10,6,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step450238 : Forces 13 101 18 [1,4,0,8,7,13,10,6,17,3,9,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step448164 : Forces 13 101 17 [1,4,0,8,7,13,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step450236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441095 : Forces 13 101 16 [1,4,0,8,7,13,10,6,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step448164
  decide +kernel

theorem step423956 : Forces 13 101 15 [1,4,0,8,7,13,10,6,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441095
  decide +kernel

theorem step387229 : Forces 13 101 14 [1,4,0,8,7,13,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423956
  decide +kernel

theorem step387230 : Forces 13 101 14 [1,4,0,8,7,0,10,6,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step318174 : Forces 13 101 13 [1,4,0,8,7,0,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387228⟩, True.intro⟩, True.intro⟩, step387229⟩, True.intro⟩, True.intro⟩, step387230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224862 : Forces 13 101 12 [1,4,0,8,7,0,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318174
  decide +kernel

theorem step146281 : Forces 13 101 11 [1,4,0,8,7,0,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224862
  decide +kernel

theorem step146282 : Forces 13 101 11 [1,4,0,8,7,0,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step85045 : Forces 13 101 10 [1,4,0,8,7,0,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146279⟩, True.intro⟩, True.intro⟩, step146280⟩, step146281⟩, True.intro⟩, step146282⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40903 : Forces 13 101 9 [1,4,0,8,7,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85041⟩, True.intro⟩, True.intro⟩, step85042⟩, step85043⟩, True.intro⟩, step85044⟩, True.intro⟩, step85045⟩, True.intro⟩
  decide +kernel

theorem step85046 : Forces 13 101 10 [1,4,0,0,7,8,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146283 : Forces 13 101 11 [1,4,9,0,7,8,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146284 : Forces 13 101 11 [1,4,9,10,7,8,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step224863 : Forces 13 101 12 [1,4,9,0,7,8,10,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224864 : Forces 13 101 12 [1,4,9,11,7,8,10,6,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step224865 : Forces 13 101 12 [1,4,9,0,7,8,10,6,11,3,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step224866 : Forces 13 101 12 [1,4,9,0,7,8,10,6,0,3,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step146285 : Forces 13 101 11 [1,4,9,0,7,8,10,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224865⟩, True.intro⟩, step224866⟩, True.intro⟩
  decide +kernel

theorem step146286 : Forces 13 101 11 [1,4,9,0,7,8,0,6,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146287 : Forces 13 101 11 [1,4,9,0,7,8,0,6,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step85047 : Forces 13 101 10 [1,4,9,0,7,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146284⟩, True.intro⟩, True.intro⟩, step146285⟩, True.intro⟩, step146286⟩, True.intro⟩, step146287⟩, True.intro⟩
  decide +kernel

theorem step146288 : Forces 13 101 11 [1,4,0,9,7,8,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146289 : Forces 13 101 11 [1,4,10,9,7,8,0,6,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step146290 : Forces 13 101 11 [1,4,0,9,7,8,10,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step146291 : Forces 13 101 11 [1,4,0,9,7,8,0,6,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step146292 : Forces 13 101 11 [1,4,0,9,7,8,0,6,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step85048 : Forces 13 101 10 [1,4,0,9,7,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146290⟩, True.intro⟩, step146291⟩, True.intro⟩, step146292⟩, True.intro⟩
  decide +kernel

theorem step85049 : Forces 13 101 10 [1,4,0,0,7,8,9,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step85050 : Forces 13 101 10 [1,4,0,0,7,8,0,6,9,3,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step146293 : Forces 13 101 11 [1,4,0,0,7,8,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146294 : Forces 13 101 11 [1,4,10,0,7,8,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387231 : Forces 13 101 14 [1,4,0,10,7,8,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387232 : Forces 13 101 14 [1,4,13,10,7,8,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step448165 : Forces 13 101 17 [1,4,0,10,7,8,13,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448166 : Forces 13 101 17 [1,4,16,10,7,8,13,6,0,3,9,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step448167 : Forces 13 101 17 [1,4,0,10,7,8,13,6,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step441096 : Forces 13 101 16 [1,4,0,10,7,8,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423957 : Forces 13 101 15 [1,4,0,10,7,8,13,6,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step441096
  decide +kernel

theorem step387233 : Forces 13 101 14 [1,4,0,10,7,8,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423957
  decide +kernel

theorem step387234 : Forces 13 101 14 [1,4,0,10,7,8,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318175 : Forces 13 101 13 [1,4,0,10,7,8,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387233⟩, True.intro⟩, step387234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224867 : Forces 13 101 12 [1,4,0,10,7,8,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318175
  decide +kernel

theorem step146295 : Forces 13 101 11 [1,4,0,10,7,8,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224867
  decide +kernel

theorem step387235 : Forces 13 101 14 [1,4,0,0,7,8,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step387236 : Forces 13 101 14 [1,4,13,0,7,8,10,6,0,3,9,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step450239 : Forces 13 101 18 [1,4,0,13,7,8,10,6,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450970 : Forces 13 101 20 [1,4,17,13,7,8,10,6,0,3,9,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450971 : Forces 13 101 20 [1,4,17,13,7,8,10,6,19,3,9,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step450788 : Forces 13 101 19 [1,4,17,13,7,8,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step450970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450240 : Forces 13 101 18 [1,4,17,13,7,8,10,6,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step450788
  decide +kernel

theorem step450241 : Forces 13 101 18 [1,4,0,13,7,8,10,6,17,3,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step448168 : Forces 13 101 17 [1,4,0,13,7,8,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step450239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441097 : Forces 13 101 16 [1,4,0,13,7,8,10,6,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step448168
  decide +kernel

theorem step423958 : Forces 13 101 15 [1,4,0,13,7,8,10,6,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step441097
  decide +kernel

theorem step387237 : Forces 13 101 14 [1,4,0,13,7,8,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423958
  decide +kernel

theorem step387238 : Forces 13 101 14 [1,4,0,0,7,8,10,6,13,3,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step318176 : Forces 13 101 13 [1,4,0,0,7,8,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387236⟩, step387237⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224868 : Forces 13 101 12 [1,4,0,0,7,8,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318176
  decide +kernel

theorem step146296 : Forces 13 101 11 [1,4,0,0,7,8,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224868
  decide +kernel

theorem step146297 : Forces 13 101 11 [1,4,0,0,7,8,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step85051 : Forces 13 101 10 [1,4,0,0,7,8,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146294⟩, step146295⟩, True.intro⟩, True.intro⟩, step146296⟩, True.intro⟩, step146297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40904 : Forces 13 101 9 [1,4,0,0,7,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85047⟩, step85048⟩, True.intro⟩, True.intro⟩, step85049⟩, True.intro⟩, step85050⟩, True.intro⟩, step85051⟩, True.intro⟩
  decide +kernel

theorem step85052 : Forces 13 101 10 [1,4,0,0,7,0,8,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step85053 : Forces 13 101 10 [1,4,9,0,7,0,8,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step146298 : Forces 13 101 11 [1,4,0,9,7,0,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146299 : Forces 13 101 11 [1,4,10,9,7,0,8,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224869 : Forces 13 101 12 [1,4,0,9,7,10,8,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224870 : Forces 13 101 12 [1,4,11,9,7,10,8,6,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step224871 : Forces 13 101 12 [1,4,0,9,7,10,8,6,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224872 : Forces 13 101 12 [1,4,0,9,7,10,8,6,0,3,11,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step146300 : Forces 13 101 11 [1,4,0,9,7,10,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224871⟩, True.intro⟩, step224872⟩, True.intro⟩
  decide +kernel

theorem step146301 : Forces 13 101 11 [1,4,0,9,7,0,8,6,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step224873 : Forces 13 101 12 [1,4,0,9,7,0,8,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224874 : Forces 13 101 12 [1,4,11,9,7,0,8,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450242 : Forces 13 101 18 [1,4,0,9,7,11,8,6,0,3,10,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450243 : Forces 13 101 18 [1,4,17,9,7,11,8,6,0,3,10,2] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step450244 : Forces 13 101 18 [1,4,0,9,7,11,8,6,17,3,10,2] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step448169 : Forces 13 101 17 [1,4,0,9,7,11,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step450242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441098 : Forces 13 101 16 [1,4,0,9,7,11,8,6,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step448169
  decide +kernel

theorem step423959 : Forces 13 101 15 [1,4,0,9,7,11,8,6,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441098
  decide +kernel

theorem step387239 : Forces 13 101 14 [1,4,0,9,7,11,8,6,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step423959
  decide +kernel

theorem step318177 : Forces 13 101 13 [1,4,0,9,7,11,8,6,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387239
  decide +kernel

theorem step224875 : Forces 13 101 12 [1,4,0,9,7,11,8,6,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318177
  decide +kernel

theorem step224876 : Forces 13 101 12 [1,4,0,9,7,0,8,6,11,3,10,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146302 : Forces 13 101 11 [1,4,0,9,7,0,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step224873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224874⟩, True.intro⟩, True.intro⟩, step224875⟩, True.intro⟩, True.intro⟩, step224876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85054 : Forces 13 101 10 [1,4,0,9,7,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146299⟩, True.intro⟩, True.intro⟩, step146300⟩, True.intro⟩, True.intro⟩, step146301⟩, True.intro⟩, step146302⟩, True.intro⟩
  decide +kernel

theorem step146303 : Forces 13 101 11 [1,4,0,0,7,9,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146304 : Forces 13 101 11 [1,4,10,0,7,9,8,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step146305 : Forces 13 101 11 [1,4,0,10,7,9,8,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step146306 : Forces 13 101 11 [1,4,0,0,7,9,8,6,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step224877 : Forces 13 101 12 [1,4,0,0,7,9,8,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step224878 : Forces 13 101 12 [1,4,11,0,7,9,8,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450972 : Forces 13 101 20 [1,4,0,11,7,9,8,6,0,3,10,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450973 : Forces 13 101 20 [1,4,19,11,7,9,8,6,0,3,10,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step451006 : Forces 13 101 21 [1,4,0,11,7,9,8,6,19,3,10,2] [20] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step451007 : Forces 13 101 21 [1,4,20,11,7,9,8,6,19,3,10,2] [] Required := by
  refine collision 2 5 7 11 38 ?_
  decide +kernel

theorem step450974 : Forces 13 101 20 [1,4,0,11,7,9,8,6,19,3,10,2] [] Required := by
  refine splitGap ?_ step451006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step451007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450789 : Forces 13 101 19 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step450972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450245 : Forces 13 101 18 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step450789
  decide +kernel

theorem step448170 : Forces 13 101 17 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step450245
  decide +kernel

theorem step441099 : Forces 13 101 16 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine advance 4 6 ?_ step448170
  decide +kernel

theorem step423960 : Forces 13 101 15 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441099
  decide +kernel

theorem step387240 : Forces 13 101 14 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step423960
  decide +kernel

theorem step318178 : Forces 13 101 13 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387240
  decide +kernel

theorem step224879 : Forces 13 101 12 [1,4,0,11,7,9,8,6,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318178
  decide +kernel

theorem step224880 : Forces 13 101 12 [1,4,0,0,7,9,8,6,11,3,10,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step146307 : Forces 13 101 11 [1,4,0,0,7,9,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step224877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224878⟩, step224879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85055 : Forces 13 101 10 [1,4,0,0,7,9,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146304⟩, step146305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146306⟩, True.intro⟩, step146307⟩, True.intro⟩
  decide +kernel

theorem step85056 : Forces 13 101 10 [1,4,0,0,7,0,8,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step85057 : Forces 13 101 10 [1,4,0,0,7,0,8,6,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step40905 : Forces 13 101 9 [1,4,0,0,7,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85053⟩, step85054⟩, True.intro⟩, step85055⟩, True.intro⟩, True.intro⟩, step85056⟩, True.intro⟩, step85057⟩, True.intro⟩
  decide +kernel

theorem step40906 : Forces 13 101 9 [1,4,0,0,7,0,0,6,8,3,0,2] [] Required := by
  refine priced 10003 [(269,p 0x64c5a862d2316832a94629134618830c2),(215,p 0x64c5a862d231682a990628d34518828c2),(215,p 0x64c5a862d231682a88e628d2c518828c2),(215,p 0x3262d431692278c628d24318818c2),(215,p 0x3262d431692278c628b24318818c2),(323,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step85058 : Forces 13 101 10 [1,4,0,0,7,0,0,6,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step85059 : Forces 13 101 10 [1,4,9,0,7,0,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318179 : Forces 13 101 13 [1,4,0,9,7,0,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step318180 : Forces 13 101 13 [1,4,12,9,7,0,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step423961 : Forces 13 101 15 [1,4,0,9,7,12,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423962 : Forces 13 101 15 [1,4,14,9,7,12,0,6,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step441100 : Forces 13 101 16 [1,4,0,9,7,12,14,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441101 : Forces 13 101 16 [1,4,15,9,7,12,14,6,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441102 : Forces 13 101 16 [1,4,0,9,7,12,14,6,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step423963 : Forces 13 101 15 [1,4,0,9,7,12,14,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423964 : Forces 13 101 15 [1,4,0,9,7,12,0,6,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x54839841ca2c518828c2)] ?_
  decide +kernel

theorem step387241 : Forces 13 101 14 [1,4,0,9,7,12,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423963⟩, True.intro⟩, step423964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318181 : Forces 13 101 13 [1,4,0,9,7,12,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387241
  decide +kernel

theorem step423965 : Forces 13 101 15 [1,4,0,9,7,0,12,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423966 : Forces 13 101 15 [1,4,14,9,7,0,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step441103 : Forces 13 101 16 [1,4,0,9,7,14,12,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450246 : Forces 13 101 18 [1,4,15,9,7,14,12,6,0,3,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450247 : Forces 13 101 18 [1,4,15,9,7,14,12,6,17,3,8,2] [] Required := by
  refine collision 3 6 8 12 30 ?_
  decide +kernel

theorem step448171 : Forces 13 101 17 [1,4,15,9,7,14,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step450246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441104 : Forces 13 101 16 [1,4,15,9,7,14,12,6,0,3,8,2] [] Required := by
  refine advance 3 5 ?_ step448171
  decide +kernel

theorem step441105 : Forces 13 101 16 [1,4,0,9,7,14,12,6,15,3,8,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step423967 : Forces 13 101 15 [1,4,0,9,7,14,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441104⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423968 : Forces 13 101 15 [1,4,0,9,7,0,12,6,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831431882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step387242 : Forces 13 101 14 [1,4,0,9,7,0,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423966⟩, True.intro⟩, True.intro⟩, step423967⟩, True.intro⟩, True.intro⟩, step423968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318182 : Forces 13 101 13 [1,4,0,9,7,0,12,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387242
  decide +kernel

theorem step318183 : Forces 13 101 13 [1,4,0,9,7,0,0,6,12,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c831431882c518828c2)] ?_
  decide +kernel

theorem step224881 : Forces 13 101 12 [1,4,0,9,7,0,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318180⟩, True.intro⟩, True.intro⟩, step318181⟩, step318182⟩, True.intro⟩, step318183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146308 : Forces 13 101 11 [1,4,0,9,7,0,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224881
  decide +kernel

theorem step85060 : Forces 13 101 10 [1,4,0,9,7,0,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146308
  decide +kernel

theorem step318184 : Forces 13 101 13 [1,4,0,0,7,9,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step318185 : Forces 13 101 13 [1,4,12,0,7,9,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step423969 : Forces 13 101 15 [1,4,0,12,7,9,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423970 : Forces 13 101 15 [1,4,14,12,7,9,0,6,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step441106 : Forces 13 101 16 [1,4,0,12,7,9,14,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441107 : Forces 13 101 16 [1,4,15,12,7,9,14,6,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441108 : Forces 13 101 16 [1,4,0,12,7,9,14,6,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step423971 : Forces 13 101 15 [1,4,0,12,7,9,14,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441109 : Forces 13 101 16 [1,4,0,12,7,9,0,6,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441110 : Forces 13 101 16 [1,4,15,12,7,9,0,6,14,3,8,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step441111 : Forces 13 101 16 [1,4,0,12,7,9,15,6,14,3,8,2] [] Required := by
  refine collision 4 7 7 11 31 ?_
  decide +kernel

theorem step423972 : Forces 13 101 15 [1,4,0,12,7,9,0,6,14,3,8,2] [] Required := by
  refine splitGap ?_ step441109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387243 : Forces 13 101 14 [1,4,0,12,7,9,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423971⟩, True.intro⟩, step423972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318186 : Forces 13 101 13 [1,4,0,12,7,9,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387243
  decide +kernel

theorem step423973 : Forces 13 101 15 [1,4,0,0,7,9,12,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423974 : Forces 13 101 15 [1,4,14,0,7,9,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step423975 : Forces 13 101 15 [1,4,0,14,7,9,12,6,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423976 : Forces 13 101 15 [1,4,0,0,7,9,12,6,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387244 : Forces 13 101 14 [1,4,0,0,7,9,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423974⟩, step423975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318187 : Forces 13 101 13 [1,4,0,0,7,9,12,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387244
  decide +kernel

theorem step318188 : Forces 13 101 13 [1,4,0,0,7,9,0,6,12,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e610728f2c518820c2),(588,p 0x1120e60e728d24418820c2),(589,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step224882 : Forces 13 101 12 [1,4,0,0,7,9,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318185⟩, step318186⟩, True.intro⟩, True.intro⟩, step318187⟩, True.intro⟩, step318188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146309 : Forces 13 101 11 [1,4,0,0,7,9,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224882
  decide +kernel

theorem step85061 : Forces 13 101 10 [1,4,0,0,7,9,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146309
  decide +kernel

theorem step318189 : Forces 13 101 13 [1,4,0,0,7,0,9,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step318190 : Forces 13 101 13 [1,4,12,0,7,0,9,6,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step423977 : Forces 13 101 15 [1,4,0,12,7,0,9,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423978 : Forces 13 101 15 [1,4,14,12,7,0,9,6,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step448172 : Forces 13 101 17 [1,4,0,12,7,14,9,6,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448173 : Forces 13 101 17 [1,4,16,12,7,14,9,6,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step448174 : Forces 13 101 17 [1,4,0,12,7,14,9,6,16,3,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step441112 : Forces 13 101 16 [1,4,0,12,7,14,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step448172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423979 : Forces 13 101 15 [1,4,0,12,7,14,9,6,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step441112
  decide +kernel

theorem step423980 : Forces 13 101 15 [1,4,0,12,7,0,9,6,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step387245 : Forces 13 101 14 [1,4,0,12,7,0,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423978⟩, True.intro⟩, True.intro⟩, step423979⟩, True.intro⟩, True.intro⟩, step423980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318191 : Forces 13 101 13 [1,4,0,12,7,0,9,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387245
  decide +kernel

theorem step423981 : Forces 13 101 15 [1,4,0,0,7,12,9,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423982 : Forces 13 101 15 [1,4,14,0,7,12,9,6,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step423983 : Forces 13 101 15 [1,4,0,14,7,12,9,6,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423984 : Forces 13 101 15 [1,4,0,0,7,12,9,6,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387246 : Forces 13 101 14 [1,4,0,0,7,12,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423982⟩, step423983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318192 : Forces 13 101 13 [1,4,0,0,7,12,9,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387246
  decide +kernel

theorem step318193 : Forces 13 101 13 [1,4,0,0,7,0,9,6,12,3,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step224883 : Forces 13 101 12 [1,4,0,0,7,0,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318190⟩, step318191⟩, True.intro⟩, step318192⟩, True.intro⟩, True.intro⟩, step318193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146310 : Forces 13 101 11 [1,4,0,0,7,0,9,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224883
  decide +kernel

theorem step85062 : Forces 13 101 10 [1,4,0,0,7,0,9,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146310
  decide +kernel

theorem step85063 : Forces 13 101 10 [1,4,0,0,7,0,0,6,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step40907 : Forces 13 101 9 [1,4,0,0,7,0,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step85058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85059⟩, step85060⟩, True.intro⟩, step85061⟩, step85062⟩, True.intro⟩, step85063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18405 : Forces 13 101 8 [1,4,0,0,7,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step40901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40902⟩, step40903⟩, True.intro⟩, step40904⟩, step40905⟩, True.intro⟩, step40906⟩, True.intro⟩, step40907⟩, True.intro⟩
  decide +kernel

end Pure13L101
