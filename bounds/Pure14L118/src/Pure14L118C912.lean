import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11553 : Forces 14 118 9 [1,0,0,7,0,0,6,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d281493934472906962882),(2,p 0x1b6d529281293913c62904922082),(2,p 0x36aa64a503c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76932 : Forces 14 118 12 [1,8,0,7,0,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step76933 : Forces 14 118 12 [1,8,11,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4d11ca40a51852882942),(869,p 0x1b6d529281293913c52902946),(435,p 0xdaea92940949c89a2948)] ?_
  decide +kernel

theorem step124840 : Forces 14 118 13 [1,8,0,7,11,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124841 : Forces 14 118 13 [1,8,12,7,11,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x6db54a4a0524e4483143188),(477,p 0x36daa5250252722398a),(476,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step124842 : Forces 14 118 13 [1,8,0,7,11,12,6,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step124843 : Forces 14 118 13 [1,8,0,7,11,0,6,4,12,0,0,3,2] [] Required := by
  refine priced 10002 [(423,p 0x36d9aa48b520528e4c831441882c518828c2),(140,p 0x36d98a48a520528e4c831441882c518828c2),(423,p 0x36d98a48a520528e4c831439882c518828c2),(282,p 0x6ca528398c24318818c2)] ?_
  decide +kernel

theorem step124844 : Forces 14 118 13 [1,8,0,7,11,0,6,4,0,12,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c831439882c518828c2),(869,p 0x366ad454a4a0524e44831431882c418820c2)] ?_
  decide +kernel

theorem step156716 : Forces 14 118 14 [1,8,0,7,11,0,6,4,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156717 : Forces 14 118 14 [1,8,13,7,11,0,6,4,0,0,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step156718 : Forces 14 118 14 [1,8,0,7,11,13,6,4,0,0,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x36a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step156719 : Forces 14 118 14 [1,8,0,7,11,0,6,4,13,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step156720 : Forces 14 118 14 [1,8,0,7,11,0,6,4,0,13,12,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cb4a0524e4c831441882c518828c2),(1,p 0x54a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step124845 : Forces 14 118 13 [1,8,0,7,11,0,6,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step156716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156717⟩, True.intro⟩, True.intro⟩, step156718⟩, True.intro⟩, True.intro⟩, step156719⟩, step156720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76934 : Forces 14 118 12 [1,8,0,7,11,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124841⟩, True.intro⟩, True.intro⟩, step124842⟩, True.intro⟩, True.intro⟩, step124843⟩, step124844⟩, step124845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76935 : Forces 14 118 12 [1,8,0,7,0,11,6,4,0,0,0,3,2] [] Required := by
  refine priced 9999 [(423,p 0x6db5ca4a0524e25262239482c418820c2),(422,p 0x6db54a4a0524e252622394824418820c2),(563,p 0x36daa525025271e314824418820c2),(282,p 0x36aa64a5025271a294824318818c2)] ?_
  decide +kernel

theorem step76936 : Forces 14 118 12 [1,8,0,7,0,0,6,4,11,0,0,3,2] [] Required := by
  refine priced 9999 [(181,p 0x6db35491aa40d51caa6494844618830c2),(361,p 0x6db35491aa40b51caa6414834518828c2),(241,p 0x36b94a48a52089a29482c418820c2),(542,p 0x6ca528796294824318818c2)] ?_
  decide +kernel

theorem step76937 : Forces 14 118 12 [1,8,0,7,0,0,6,4,0,11,0,3,2] [] Required := by
  refine priced 10001 [(238,p 0x6cd5a8d9a940b49c9a241482c518828c2),(40,p 0x6cd5a8a94940a49c9a231482c418820c2),(793,p 0x6cd5a8a94940a49c8a231482c418820c2),(40,p 0x6cd5a8a94940a49c89e31482c418820c2),(79,p 0x6cd5a8a94940949c89e31482c418820c2),(120,p 0x6cd5a8a94940949c89e314824418820c2),(79,p 0x6cd5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step124846 : Forces 14 118 13 [1,8,0,7,0,0,6,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step124847 : Forces 14 118 13 [1,8,12,7,0,0,6,4,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x6d529281293913c62902946),(1,p 0x2a992940949c7962948)] ?_
  decide +kernel

theorem step156721 : Forces 14 118 14 [1,8,0,7,12,0,6,4,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156722 : Forces 14 118 14 [1,8,13,7,12,0,6,4,0,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step156723 : Forces 14 118 14 [1,8,0,7,12,13,6,4,0,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step156724 : Forces 14 118 14 [1,8,0,7,12,0,6,4,13,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step156725 : Forces 14 118 14 [1,8,0,7,12,0,6,4,0,13,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cb4a0524e4c831441882c518828c2),(1,p 0x54a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step124848 : Forces 14 118 13 [1,8,0,7,12,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step156721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156722⟩, True.intro⟩, True.intro⟩, step156723⟩, True.intro⟩, True.intro⟩, step156724⟩, step156725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124849 : Forces 14 118 13 [1,8,0,7,0,12,6,4,0,0,11,3,2] [] Required := by
  refine priced 9998 [(78,p 0x1b6cd4a06a4e292626414834518828c2),(547,p 0x1b54a4a04a4e25262239482c418820c2),(781,p 0xdaa525025271e314824418820c2),(703,p 0x2a992940529418c6)] ?_
  decide +kernel

theorem step124850 : Forces 14 118 13 [1,8,0,7,0,0,6,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step124851 : Forces 14 118 13 [1,8,0,7,0,0,6,4,0,12,11,3,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a940b49c9a241482c518828c2),(1111,p 0xa94940949c89e314824418820c2),(139,p 0xa92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step76938 : Forces 14 118 12 [1,8,0,7,0,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step124846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124847⟩, True.intro⟩, step124848⟩, step124849⟩, True.intro⟩, True.intro⟩, step124850⟩, step124851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40173 : Forces 14 118 11 [1,8,0,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76933⟩, True.intro⟩, step76934⟩, step76935⟩, True.intro⟩, True.intro⟩, step76936⟩, step76937⟩, step76938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21554 : Forces 14 118 10 [1,8,0,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step40173
  decide +kernel

theorem step11554 : Forces 14 118 9 [1,8,0,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21554
  decide +kernel

theorem step11555 : Forces 14 118 9 [1,0,8,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0xdb6d96940a49c9a2394818a3162882),(340,p 0xdb6a94940949c89e314814a3122082),(340,p 0x6db54a4a04a4e44f18a4122082),(243,p 0x6d55494a04a4e44d14a4122082),(97,p 0x36aa64a5034b14a4122082)] ?_
  decide +kernel

theorem step11556 : Forces 14 118 9 [1,0,0,7,8,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 100 [(4,p 0xdb6d96940a49c99062883106962882),(4,p 0xdb6d96940a49c99062873106962882),(2,p 0xdb6a94940949c89062873105962882),(2,p 0x1ab5894a438a1082),(1,p 0x316b0a1082),(7,p 0xa1082)] ?_
  decide +kernel

theorem step11557 : Forces 14 118 9 [1,0,0,7,0,8,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step11558 : Forces 14 118 9 [1,0,0,7,0,0,6,4,8,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11559 : Forces 14 118 9 [1,0,0,7,0,0,6,4,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d281493934472906962882),(1,p 0xd9ab51529281293913c62904922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step11560 : Forces 14 118 9 [1,0,0,7,0,0,6,4,0,0,8,3,2] [] Required := by
  refine priced 100 [(3,p 0x6db35281a93934482907962882),(4,p 0x6d525281293913c52905922082),(3,p 0x6d325281293912c529048e1882),(7,p 0x2a992940f2c529048a1082),(8,p 0xa92948f2c529038a1082),(5,p 0x2a4a5234529438a1082)] ?_
  decide +kernel

theorem step4868 : Forces 14 118 8 [1,0,0,7,0,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11554⟩, step11555⟩, True.intro⟩, step11556⟩, step11557⟩, True.intro⟩, True.intro⟩, step11558⟩, step11559⟩, step11560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11561 : Forces 14 118 9 [1,0,0,0,7,0,6,4,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step76939 : Forces 14 118 12 [1,8,0,0,7,0,6,4,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step124852 : Forces 14 118 13 [1,8,11,0,7,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step124853 : Forces 14 118 13 [1,8,11,12,7,0,6,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step124854 : Forces 14 118 13 [1,8,11,0,7,12,6,4,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step156726 : Forces 14 118 14 [1,8,11,0,7,0,6,4,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step156727 : Forces 14 118 14 [1,8,11,13,7,0,6,4,12,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step156728 : Forces 14 118 14 [1,8,11,0,7,13,6,4,12,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step156729 : Forces 14 118 14 [1,8,11,0,7,0,6,4,12,13,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1b356a1ab48d5a05ace54931488c41852082902),(1,p 0x1b356a1ab48d5a05ace4c931488c41852082902),(1,p 0x6cd5a85ad24c831468a41852082902)] ?_
  decide +kernel

theorem step156730 : Forces 14 118 14 [1,8,11,0,7,0,6,4,12,0,13,3,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step124855 : Forces 14 118 13 [1,8,11,0,7,0,6,4,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step156726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156727⟩, True.intro⟩, step156728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156729⟩, step156730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124856 : Forces 14 118 13 [1,8,11,0,7,0,6,4,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step124857 : Forces 14 118 13 [1,8,11,0,7,0,6,4,0,0,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e44831458a41842082102),(1428,p 0x2a99294063182108)] ?_
  decide +kernel

theorem step76940 : Forces 14 118 12 [1,8,11,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124853⟩, True.intro⟩, step124854⟩, True.intro⟩, True.intro⟩, step124855⟩, step124856⟩, step124857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124858 : Forces 14 118 13 [1,8,0,11,7,0,6,4,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step124859 : Forces 14 118 13 [1,8,12,11,7,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x6db54a4a0524e4483143188),(477,p 0x36daa5250252722398a),(476,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step124860 : Forces 14 118 13 [1,8,0,11,7,12,6,4,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step124861 : Forces 14 118 13 [1,8,0,11,7,0,6,4,12,0,0,3,2] [] Required := by
  refine priced 51 [(3,p 0x36d9aa48d5205a8e4c9314418834518828c2),(1,p 0x36d94a48a520528e4c831439882c518828c2),(2,p 0x1b294a1e318a24318818c2)] ?_
  decide +kernel

theorem step124862 : Forces 14 118 13 [1,8,0,11,7,0,6,4,0,12,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c831439882c518828c2),(869,p 0x366ad454a4a0524e44831431882c418820c2)] ?_
  decide +kernel

theorem step156731 : Forces 14 118 14 [1,8,0,11,7,0,6,4,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171848 : Forces 14 118 15 [1,8,13,11,7,0,6,4,0,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c99062873103186),(2,p 0x1b54a4a04a4e4473143188),(2,p 0x55325281e318a)] ?_
  decide +kernel

theorem step171849 : Forces 14 118 15 [1,8,13,11,7,14,6,4,0,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step171850 : Forces 14 118 15 [1,8,13,11,7,0,6,4,14,0,12,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step171851 : Forces 14 118 15 [1,8,13,11,7,0,6,4,0,14,12,3,2] [] Required := by
  refine collision 2 5 9 13 31 ?_
  decide +kernel

theorem step156732 : Forces 14 118 14 [1,8,13,11,7,0,6,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step171848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171849⟩, True.intro⟩, True.intro⟩, step171850⟩, step171851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156733 : Forces 14 118 14 [1,8,0,11,7,13,6,4,0,0,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step156734 : Forces 14 118 14 [1,8,0,11,7,0,6,4,13,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step171852 : Forces 14 118 15 [1,8,0,11,7,0,6,4,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171853 : Forces 14 118 15 [1,8,14,11,7,0,6,4,0,13,12,3,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step171854 : Forces 14 118 15 [1,8,0,11,7,14,6,4,0,13,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a04a4e24318818c2)] ?_
  decide +kernel

theorem step171855 : Forces 14 118 15 [1,8,0,11,7,0,6,4,14,13,12,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step156735 : Forces 14 118 14 [1,8,0,11,7,0,6,4,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step171852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171853⟩, True.intro⟩, True.intro⟩, step171854⟩, True.intro⟩, True.intro⟩, step171855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124863 : Forces 14 118 13 [1,8,0,11,7,0,6,4,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step156731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156732⟩, True.intro⟩, True.intro⟩, step156733⟩, True.intro⟩, True.intro⟩, step156734⟩, step156735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76941 : Forces 14 118 12 [1,8,0,11,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step124858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124859⟩, True.intro⟩, True.intro⟩, step124860⟩, True.intro⟩, True.intro⟩, step124861⟩, step124862⟩, step124863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step76942 : Forces 14 118 12 [1,8,0,0,7,11,6,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(149,p 0x6db6cd4a06a4e292614929344718838c2),(1045,p 0x1b6d5292812938d24418820c2),(448,p 0x1b555252812938b1c318818c2)] ?_
  decide +kernel

theorem step76943 : Forces 14 118 12 [1,8,0,0,7,0,6,4,11,0,0,3,2] [] Required := by
  refine priced 10002 [(66,p 0x6db35491aa40d51ca94629344618830c2),(524,p 0x6db35491aa40b51c992629134518828c2),(131,p 0x6db2d4914a40a51c990628f2c518828c2),(427,p 0x6ca52878c628b24318818c2)] ?_
  decide +kernel

theorem step76944 : Forces 14 118 12 [1,8,0,0,7,0,6,4,0,11,0,3,2] [] Required := by
  refine priced 10002 [(323,p 0x6cd5a8d9a940b49c992629134518828c2),(322,p 0x6cd5a8a94940a49c890628d2c418820c2),(645,p 0x6cd5a8a94940949c890628b2c418820c2)] ?_
  decide +kernel

theorem step124864 : Forces 14 118 13 [1,8,0,0,7,0,6,4,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step156736 : Forces 14 118 14 [1,8,12,0,7,0,6,4,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step156737 : Forces 14 118 14 [1,8,12,13,7,0,6,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step156738 : Forces 14 118 14 [1,8,12,0,7,13,6,4,0,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step156739 : Forces 14 118 14 [1,8,12,0,7,0,6,4,13,0,11,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xd94a4911cc5162106),(2222,p 0x14a5073182908),(2223,p 0xa5282108)] ?_
  decide +kernel

theorem step156740 : Forces 14 118 14 [1,8,12,0,7,0,6,4,0,13,11,3,2] [] Required := by
  refine priced 10003 [(278,p 0x6cd4a0624e4c931488c41852082902),(1111,p 0x54a4a04a4e44831458a41842082102)] ?_
  decide +kernel

theorem step124865 : Forces 14 118 13 [1,8,12,0,7,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step156736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step156737⟩, True.intro⟩, step156738⟩, True.intro⟩, True.intro⟩, step156739⟩, step156740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156741 : Forces 14 118 14 [1,8,0,12,7,0,6,4,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step156742 : Forces 14 118 14 [1,8,13,12,7,0,6,4,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b54a4a04a4e4483143188),(1,p 0x154c94a0318c),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step156743 : Forces 14 118 14 [1,8,0,12,7,13,6,4,0,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step156744 : Forces 14 118 14 [1,8,0,12,7,0,6,4,13,0,11,3,2] [] Required := by
  refine priced 10004 [(732,p 0xd9aa48d520528e4c9314418834518828c2),(488,p 0xa528318c24318818c2),(731,p 0x631818c6)] ?_
  decide +kernel

theorem step156745 : Forces 14 118 14 [1,8,0,12,7,0,6,4,0,13,11,3,2] [] Required := by
  refine priced 9998 [(339,p 0x6cd4a05a4e4c9314418834518828c2),(847,p 0x54a4a04a4e44831431882c418820c2),(678,p 0x94a418c6)] ?_
  decide +kernel

theorem step124866 : Forces 14 118 13 [1,8,0,12,7,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step156741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156742⟩, True.intro⟩, True.intro⟩, step156743⟩, True.intro⟩, True.intro⟩, step156744⟩, step156745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124867 : Forces 14 118 13 [1,8,0,0,7,12,6,4,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x55325281218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step124868 : Forces 14 118 13 [1,8,0,0,7,0,6,4,12,0,11,3,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step124869 : Forces 14 118 13 [1,8,0,0,7,0,6,4,0,12,11,3,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a940d49ca9262913c518828c2),(1177,p 0xa92940949c88e628b24318818c2),(2058,p 0x1218c6)] ?_
  decide +kernel

theorem step76945 : Forces 14 118 12 [1,8,0,0,7,0,6,4,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step124864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step124865⟩, step124866⟩, True.intro⟩, step124867⟩, True.intro⟩, True.intro⟩, step124868⟩, step124869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40174 : Forces 14 118 11 [1,8,0,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step76939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step76940⟩, step76941⟩, True.intro⟩, step76942⟩, True.intro⟩, True.intro⟩, step76943⟩, step76944⟩, step76945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21555 : Forces 14 118 10 [1,8,0,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step40174
  decide +kernel

theorem step11562 : Forces 14 118 9 [1,8,0,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21555
  decide +kernel

theorem step11563 : Forces 14 118 9 [1,0,8,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0xdb6d9a940d49ca94629320831e3882),(52,p 0xdb6d9a940d49ca9262911c83162882),(70,p 0xdb6d96940a49c990628f1883162882),(997,p 0xdb6a94940a49c890628b1483122082),(135,p 0xdb6a92940949c890628b1483122082),(531,p 0xdaa992940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step11564 : Forces 14 118 9 [1,0,0,8,7,0,6,4,0,0,0,3,2] [] Required := by
  refine priced 100 [(4,p 0xdb6d96940a49c99062883106962882),(4,p 0xdb6d96940a49c99062873106962882),(2,p 0xdb6a94940949c89062873105962882),(2,p 0x1ab5894a438a1082),(1,p 0x316b0a1082),(7,p 0xa1082)] ?_
  decide +kernel

theorem step11565 : Forces 14 118 9 [1,0,0,0,7,8,6,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(182,p 0xdb6d9a940a49c524c29252269a3082),(30,p 0xdb6d9a940a49c524c25252269a3082),(91,p 0xdb6d9a940949c4a4c25252269a3082),(30,p 0x6db6cd4a04a4e25261a69a3082),(182,p 0x6db5cb4a04a4e25261a6922082),(606,p 0x36daa525025271a4922082),(303,p 0x1b55325281238e1882),(364,p 0xa1082)] ?_
  decide +kernel

theorem step11566 : Forces 14 118 9 [1,0,0,0,7,0,6,4,8,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11567 : Forces 14 118 9 [1,0,0,0,7,0,6,4,0,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11568 : Forces 14 118 9 [1,0,0,0,7,0,6,4,0,0,8,3,2] [] Required := by
  refine priced 10000 [(188,p 0x6db352818939324c5226962882),(672,p 0x6d5252812939120c51a58e1882),(242,p 0x6d525281293911cc51658e1882),(215,p 0x6d5252812938f1cc51658e1882),(242,p 0x6d5252812938f1cc51648e1882),(323,p 0x1525291638a1082),(1183,p 0x25291238a1082)] ?_
  decide +kernel

theorem step4869 : Forces 14 118 8 [1,0,0,0,7,0,6,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11562⟩, step11563⟩, step11564⟩, True.intro⟩, step11565⟩, True.intro⟩, True.intro⟩, step11566⟩, step11567⟩, step11568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4870 : Forces 14 118 8 [1,0,0,0,0,7,6,4,0,0,0,3,2] [] Required := by
  refine priced 10000 [(230,p 0x1b6db35281a938d498aa68a24082),(804,p 0xdb6a94940949c79a4922082),(345,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step4871 : Forces 14 118 8 [1,0,0,0,0,0,6,4,7,0,0,3,2] [] Required := by
  refine priced 10002 [(58,p 0x1b6cd5246a9035472aaa689e3882),(410,p 0x1b6cd5246a9035472a9a26962882),(731,p 0x6d529492269648e1882),(263,p 0x6d529491e59248e1882),(994,p 0x59238a1082),(29,p 0x10840a1082)] ?_
  decide +kernel

theorem step4872 : Forces 14 118 8 [1,0,0,0,0,0,6,4,0,7,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272289a5922082)] ?_
  decide +kernel

theorem step4873 : Forces 14 118 8 [1,0,0,0,0,0,6,4,0,0,7,3,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

end Pure14L118
