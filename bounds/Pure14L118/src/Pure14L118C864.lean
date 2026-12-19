import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21076 : Forces 14 118 10 [1,6,0,0,0,0,4,0,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6b94839344f34518828c2),(2,p 0xdaaa9283913cd24418820c2),(2,p 0xaa6990838f3491c318818c2)] ?_
  decide +kernel

theorem step21077 : Forces 14 118 10 [1,6,9,0,0,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 9999 [(784,p 0x6db4c941c89e68a41842082102),(392,p 0x1b55325071e6962106),(589,p 0x154d321071e6962106),(196,p 0x154d321071e5962106),(196,p 0x5534c841c7962108),(784,p 0x55344841c7962108)] ?_
  decide +kernel

theorem step39310 : Forces 14 118 11 [1,6,0,9,0,0,4,0,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c9a2394834518828c2),(2,p 0x6d554941c89e314824418820c2),(2,p 0x154d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step39311 : Forces 14 118 11 [1,6,10,9,0,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(526,p 0x36aa64a0e44f14a40a51852882942),(1053,p 0xdaa992838f3452902946),(1053,p 0x5d34c841c7962948)] ?_
  decide +kernel

theorem step122620 : Forces 14 118 13 [1,6,0,9,10,0,4,0,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122621 : Forces 14 118 13 [1,6,12,9,10,0,4,0,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step122622 : Forces 14 118 13 [1,6,0,9,10,12,4,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(526,p 0x6d74c941c420c2c418820c2),(527,p 0x6d74c941c420c24418820c2),(526,p 0x6d54c941c420c24418820c2),(1053,p 0x2a9a2420e)] ?_
  decide +kernel

theorem step122623 : Forces 14 118 13 [1,6,0,9,10,0,4,12,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0xa92948731818c6),(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step171160 : Forces 14 118 15 [1,6,0,9,10,0,4,0,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171161 : Forces 14 118 15 [1,6,14,9,10,0,4,0,12,0,8,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b3149264a0e4473143988)] ?_
  decide +kernel

theorem step171162 : Forces 14 118 15 [1,6,0,9,10,14,4,0,12,0,8,3,2] [] Required := by
  refine priced 9 [(1,p 0x365a924c941c420c2c418820c2),(2,p 0x529444841c18c6)] ?_
  decide +kernel

theorem step179495 : Forces 14 118 16 [1,6,0,9,10,0,4,14,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179496 : Forces 14 118 16 [1,6,15,9,10,0,4,14,12,0,8,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step179497 : Forces 14 118 16 [1,6,0,9,10,15,4,14,12,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step179498 : Forces 14 118 16 [1,6,0,9,10,0,4,14,12,15,8,3,2] [] Required := by
  refine collision 7 9 9 12 26 ?_
  decide +kernel

theorem step171163 : Forces 14 118 15 [1,6,0,9,10,0,4,14,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179496⟩, True.intro⟩, True.intro⟩, step179497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171164 : Forces 14 118 15 [1,6,0,9,10,0,4,0,12,14,8,3,2] [] Required := by
  refine priced 7 [(1,p 0x264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step155479 : Forces 14 118 14 [1,6,0,9,10,0,4,0,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step171160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171161⟩, True.intro⟩, True.intro⟩, step171162⟩, True.intro⟩, step171163⟩, True.intro⟩, step171164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122624 : Forces 14 118 13 [1,6,0,9,10,0,4,0,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step155479
  decide +kernel

theorem step122625 : Forces 14 118 13 [1,6,0,9,10,0,4,0,0,12,8,3,2] [] Required := by
  refine priced 11 [(1,p 0xdaa520e44731439882c518828c2),(2,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step75090 : Forces 14 118 12 [1,6,0,9,10,0,4,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step122620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122621⟩, True.intro⟩, True.intro⟩, step122622⟩, True.intro⟩, step122623⟩, step122624⟩, step122625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39312 : Forces 14 118 11 [1,6,0,9,10,0,4,0,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step75090
  decide +kernel

theorem step39313 : Forces 14 118 11 [1,6,0,9,0,10,4,0,0,0,8,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36ba64a0e25061e394824418820c2),(769,p 0x36aa64a0e21061e314824418820c2),(770,p 0x2a990840629418c6),(769,p 0xaa64210)] ?_
  decide +kernel

theorem step39314 : Forces 14 118 11 [1,6,0,9,0,0,4,10,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step122626 : Forces 14 118 13 [1,6,0,9,0,0,4,0,10,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step122627 : Forces 14 118 13 [1,6,12,9,0,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0x6ca52499283913c52902946)] ?_
  decide +kernel

theorem step171165 : Forces 14 118 15 [1,6,0,9,12,0,4,0,10,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171166 : Forces 14 118 15 [1,6,14,9,12,0,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step179499 : Forces 14 118 16 [1,6,0,9,12,14,4,0,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179500 : Forces 14 118 16 [1,6,15,9,12,14,4,0,10,0,8,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step184212 : Forces 14 118 17 [1,6,0,9,12,14,4,15,10,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184213 : Forces 14 118 17 [1,6,16,9,12,14,4,15,10,0,8,3,2] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step184214 : Forces 14 118 17 [1,6,0,9,12,14,4,15,10,16,8,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step179501 : Forces 14 118 16 [1,6,0,9,12,14,4,15,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step184212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179502 : Forces 14 118 16 [1,6,0,9,12,14,4,0,10,15,8,3,2] [] Required := by
  refine collision 4 6 9 12 26 ?_
  decide +kernel

theorem step171167 : Forces 14 118 15 [1,6,0,9,12,14,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179501⟩, True.intro⟩, step179502⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179503 : Forces 14 118 16 [1,6,0,9,12,0,4,14,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179504 : Forces 14 118 16 [1,6,15,9,12,0,4,14,10,0,8,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step184215 : Forces 14 118 17 [1,6,0,9,12,15,4,14,10,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184216 : Forces 14 118 17 [1,6,16,9,12,15,4,14,10,0,8,3,2] [] Required := by
  refine collision 1 5 5 9 43 ?_
  decide +kernel

theorem step184217 : Forces 14 118 17 [1,6,0,9,12,15,4,14,10,16,8,3,2] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step179505 : Forces 14 118 16 [1,6,0,9,12,15,4,14,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step184215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184216⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179506 : Forces 14 118 16 [1,6,0,9,12,0,4,14,10,15,8,3,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step171168 : Forces 14 118 15 [1,6,0,9,12,0,4,14,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179504⟩, True.intro⟩, True.intro⟩, step179505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171169 : Forces 14 118 15 [1,6,0,9,12,0,4,0,10,14,8,3,2] [] Required := by
  refine priced 7 [(1,p 0x264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step155480 : Forces 14 118 14 [1,6,0,9,12,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step171165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171166⟩, True.intro⟩, True.intro⟩, step171167⟩, True.intro⟩, step171168⟩, True.intro⟩, step171169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122628 : Forces 14 118 13 [1,6,0,9,12,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step155480
  decide +kernel

theorem step122629 : Forces 14 118 13 [1,6,0,9,0,12,4,0,10,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b3149264a0e21061e314824418820c2),(1,p 0xa528890838529418c6),(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step122630 : Forces 14 118 13 [1,6,0,9,0,0,4,12,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step122631 : Forces 14 118 13 [1,6,0,9,0,0,4,0,10,12,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c9a239482c518828c2),(357,p 0x4c941c89e294824418820c2),(358,p 0x4c941c89e294824318818c2)] ?_
  decide +kernel

theorem step75091 : Forces 14 118 12 [1,6,0,9,0,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step122626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122627⟩, True.intro⟩, step122628⟩, step122629⟩, True.intro⟩, step122630⟩, True.intro⟩, step122631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39315 : Forces 14 118 11 [1,6,0,9,0,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step75091
  decide +kernel

theorem step39316 : Forces 14 118 11 [1,6,0,9,0,0,4,0,0,10,8,3,2] [] Required := by
  refine priced 10001 [(278,p 0x1b54a41c8a239482c518828c2),(555,p 0x1b54a41c8a239482c418820c2),(556,p 0x154c941c89e294824418820c2),(278,p 0x26890838f2c529018c6)] ?_
  decide +kernel

theorem step21078 : Forces 14 118 10 [1,6,0,9,0,0,4,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step39310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39311⟩, True.intro⟩, step39312⟩, step39313⟩, True.intro⟩, step39314⟩, step39315⟩, step39316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39317 : Forces 14 118 11 [1,6,0,0,9,0,4,0,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39318 : Forces 14 118 11 [1,6,10,0,9,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 9999 [(588,p 0x36daa4a0e44831468a41852082902),(392,p 0xdaa990838f1cc5162106),(785,p 0x2a9a2420e3c63142908),(1176,p 0xaa689083863182108),(784,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step122632 : Forces 14 118 13 [1,6,0,10,9,0,4,0,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36dae520e4c8314398834518828c2),(2,p 0x36aaa4a0e447314318824418820c2),(2,p 0x154d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122633 : Forces 14 118 13 [1,6,12,10,9,0,4,0,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step122634 : Forces 14 118 13 [1,6,0,10,9,12,4,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(526,p 0x6d74c941c420c2c418820c2),(527,p 0x6d74c941c420c24418820c2),(526,p 0x6d54c941c420c24418820c2),(1053,p 0x2a9a2420e)] ?_
  decide +kernel

theorem step122635 : Forces 14 118 13 [1,6,0,10,9,0,4,12,0,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0xa92948731818c6),(1,p 0x5494a418c6)] ?_
  decide +kernel

theorem step171170 : Forces 14 118 15 [1,6,0,10,9,0,4,0,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171171 : Forces 14 118 15 [1,6,14,10,9,0,4,0,12,0,8,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b3149264a0e4473143988)] ?_
  decide +kernel

theorem step171172 : Forces 14 118 15 [1,6,0,10,9,14,4,0,12,0,8,3,2] [] Required := by
  refine priced 9 [(1,p 0x365a924c941c420c2c418820c2),(2,p 0x529444841c18c6)] ?_
  decide +kernel

theorem step179507 : Forces 14 118 16 [1,6,0,10,9,0,4,14,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step184218 : Forces 14 118 17 [1,6,15,10,9,0,4,14,12,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184219 : Forces 14 118 17 [1,6,15,10,9,16,4,14,12,0,8,3,2] [] Required := by
  refine collision 2 5 5 8 34 ?_
  decide +kernel

theorem step184220 : Forces 14 118 17 [1,6,15,10,9,0,4,14,12,16,8,3,2] [] Required := by
  refine collision 0 5 8 13 41 ?_
  decide +kernel

theorem step179508 : Forces 14 118 16 [1,6,15,10,9,0,4,14,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step184218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179509 : Forces 14 118 16 [1,6,0,10,9,15,4,14,12,0,8,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step179510 : Forces 14 118 16 [1,6,0,10,9,0,4,14,12,15,8,3,2] [] Required := by
  refine collision 7 9 9 12 26 ?_
  decide +kernel

theorem step171173 : Forces 14 118 15 [1,6,0,10,9,0,4,14,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179508⟩, True.intro⟩, True.intro⟩, step179509⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171174 : Forces 14 118 15 [1,6,0,10,9,0,4,0,12,14,8,3,2] [] Required := by
  refine priced 7 [(1,p 0x264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step155481 : Forces 14 118 14 [1,6,0,10,9,0,4,0,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step171170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171171⟩, True.intro⟩, True.intro⟩, step171172⟩, True.intro⟩, step171173⟩, True.intro⟩, step171174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122636 : Forces 14 118 13 [1,6,0,10,9,0,4,0,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step155481
  decide +kernel

theorem step122637 : Forces 14 118 13 [1,6,0,10,9,0,4,0,0,12,8,3,2] [] Required := by
  refine priced 11 [(1,p 0xdaa520e44731439882c518828c2),(2,p 0x26890838731818c6)] ?_
  decide +kernel

theorem step75092 : Forces 14 118 12 [1,6,0,10,9,0,4,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step122632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122633⟩, True.intro⟩, True.intro⟩, step122634⟩, True.intro⟩, step122635⟩, step122636⟩, step122637⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39319 : Forces 14 118 11 [1,6,0,10,9,0,4,0,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step75092
  decide +kernel

theorem step39320 : Forces 14 118 11 [1,6,0,0,9,10,4,0,0,0,8,3,2] [] Required := by
  refine priced 10000 [(789,p 0x1b653250710830f2c418820c2),(264,p 0xdaa890838b24318818c2),(263,p 0xba689083891c318818c2),(2368,p 0x154d121071218c6),(263,p 0x55321081218c6)] ?_
  decide +kernel

theorem step39321 : Forces 14 118 11 [1,6,0,0,9,0,4,10,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step122638 : Forces 14 118 13 [1,6,0,0,9,0,4,0,10,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122639 : Forces 14 118 13 [1,6,12,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1b2949264a0e3c731458841842082102),(1666,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step171175 : Forces 14 118 15 [1,6,0,12,9,0,4,0,10,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step171176 : Forces 14 118 15 [1,6,14,12,9,0,4,0,10,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step179511 : Forces 14 118 16 [1,6,0,12,9,14,4,0,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179512 : Forces 14 118 16 [1,6,15,12,9,14,4,0,10,0,8,3,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step184221 : Forces 14 118 17 [1,6,0,12,9,14,4,15,10,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184222 : Forces 14 118 17 [1,6,16,12,9,14,4,15,10,0,8,3,2] [] Required := by
  refine collision 1 5 5 9 43 ?_
  decide +kernel

theorem step184223 : Forces 14 118 17 [1,6,0,12,9,14,4,15,10,16,8,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step179513 : Forces 14 118 16 [1,6,0,12,9,14,4,15,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step184221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179514 : Forces 14 118 16 [1,6,0,12,9,14,4,0,10,15,8,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step171177 : Forces 14 118 15 [1,6,0,12,9,14,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179512⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179513⟩, True.intro⟩, step179514⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179515 : Forces 14 118 16 [1,6,0,12,9,0,4,14,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179516 : Forces 14 118 16 [1,6,15,12,9,0,4,14,10,0,8,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step179517 : Forces 14 118 16 [1,6,0,12,9,15,4,14,10,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step179518 : Forces 14 118 16 [1,6,0,12,9,0,4,14,10,15,8,3,2] [] Required := by
  refine collision 6 9 9 13 28 ?_
  decide +kernel

theorem step171178 : Forces 14 118 15 [1,6,0,12,9,0,4,14,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179516⟩, True.intro⟩, True.intro⟩, step179517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171179 : Forces 14 118 15 [1,6,0,12,9,0,4,0,10,14,8,3,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a24318818c2)] ?_
  decide +kernel

theorem step155482 : Forces 14 118 14 [1,6,0,12,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step171175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171176⟩, True.intro⟩, True.intro⟩, step171177⟩, True.intro⟩, step171178⟩, True.intro⟩, step171179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122640 : Forces 14 118 13 [1,6,0,12,9,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step155482
  decide +kernel

theorem step122641 : Forces 14 118 13 [1,6,0,0,9,12,4,0,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step122642 : Forces 14 118 13 [1,6,0,0,9,0,4,12,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step122643 : Forces 14 118 13 [1,6,0,0,9,0,4,0,10,12,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x54a41c990628f2c518828c2),(357,p 0x4c941c88e628b24418820c2),(358,p 0x4c941c88e628b24318818c2)] ?_
  decide +kernel

theorem step75093 : Forces 14 118 12 [1,6,0,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step122638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122639⟩, step122640⟩, True.intro⟩, step122641⟩, True.intro⟩, step122642⟩, True.intro⟩, step122643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39322 : Forces 14 118 11 [1,6,0,0,9,0,4,0,10,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step75093
  decide +kernel

theorem step39323 : Forces 14 118 11 [1,6,0,0,9,0,4,0,0,10,8,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21079 : Forces 14 118 10 [1,6,0,0,9,0,4,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step39317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39318⟩, step39319⟩, True.intro⟩, step39320⟩, True.intro⟩, step39321⟩, step39322⟩, step39323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21080 : Forces 14 118 10 [1,6,0,0,0,9,4,0,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step21081 : Forces 14 118 10 [1,6,0,0,0,0,4,9,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 13 13 ?_
  decide +kernel

theorem step39324 : Forces 14 118 11 [1,6,0,0,0,0,4,0,9,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step39325 : Forces 14 118 11 [1,6,10,0,0,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10003 [(286,p 0x36629254941c89e58a41842082102),(1143,p 0x3652924c941c79e58841842082102),(571,p 0x14a51325071e5922106),(1429,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step122644 : Forces 14 118 13 [1,6,0,10,0,0,4,0,9,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step122645 : Forces 14 118 13 [1,6,12,10,0,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0x6ca52499283913c52902946)] ?_
  decide +kernel

theorem step171180 : Forces 14 118 15 [1,6,0,10,12,0,4,0,9,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179519 : Forces 14 118 16 [1,6,14,10,12,0,4,0,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step179520 : Forces 14 118 16 [1,6,14,10,12,15,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step179521 : Forces 14 118 16 [1,6,14,10,12,0,4,15,9,0,8,3,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step179522 : Forces 14 118 16 [1,6,14,10,12,0,4,0,9,15,8,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step171181 : Forces 14 118 15 [1,6,14,10,12,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179520⟩, True.intro⟩, step179521⟩, True.intro⟩, step179522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179523 : Forces 14 118 16 [1,6,0,10,12,14,4,0,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179524 : Forces 14 118 16 [1,6,15,10,12,14,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step184224 : Forces 14 118 17 [1,6,0,10,12,14,4,15,9,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184225 : Forces 14 118 17 [1,6,16,10,12,14,4,15,9,0,8,3,2] [] Required := by
  refine collision 0 4 5 8 33 ?_
  decide +kernel

theorem step184226 : Forces 14 118 17 [1,6,0,10,12,14,4,15,9,16,8,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step179525 : Forces 14 118 16 [1,6,0,10,12,14,4,15,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step184224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179526 : Forces 14 118 16 [1,6,0,10,12,14,4,0,9,15,8,3,2] [] Required := by
  refine collision 4 6 9 12 26 ?_
  decide +kernel

theorem step171182 : Forces 14 118 15 [1,6,0,10,12,14,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179525⟩, True.intro⟩, step179526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179527 : Forces 14 118 16 [1,6,0,10,12,0,4,14,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179528 : Forces 14 118 16 [1,6,15,10,12,0,4,14,9,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step179529 : Forces 14 118 16 [1,6,0,10,12,15,4,14,9,0,8,3,2] [] Required := by
  refine collision 4 6 6 9 27 ?_
  decide +kernel

theorem step179530 : Forces 14 118 16 [1,6,0,10,12,0,4,14,9,15,8,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step171183 : Forces 14 118 15 [1,6,0,10,12,0,4,14,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179528⟩, True.intro⟩, True.intro⟩, step179529⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171184 : Forces 14 118 15 [1,6,0,10,12,0,4,0,9,14,8,3,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step155483 : Forces 14 118 14 [1,6,0,10,12,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step171180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171181⟩, True.intro⟩, True.intro⟩, step171182⟩, True.intro⟩, step171183⟩, True.intro⟩, step171184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122646 : Forces 14 118 13 [1,6,0,10,12,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step155483
  decide +kernel

theorem step122647 : Forces 14 118 13 [1,6,0,10,0,12,4,0,9,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0x1b3149264a0e21061e314824418820c2),(1,p 0xa528890838529418c6),(1,p 0x10840529418c6)] ?_
  decide +kernel

theorem step122648 : Forces 14 118 13 [1,6,0,10,0,0,4,12,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step122649 : Forces 14 118 13 [1,6,0,10,0,0,4,0,9,12,8,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c9a239482c518828c2),(422,p 0x54a41c9a239482c518828c2),(94,p 0x4c941c89e314824418820c2),(235,p 0x4c941c89e294824418820c2),(141,p 0x13210722394a1c318818c2),(47,p 0x1321071e314a1c318818c2),(93,p 0x21081e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step75094 : Forces 14 118 12 [1,6,0,10,0,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step122644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122645⟩, True.intro⟩, step122646⟩, step122647⟩, True.intro⟩, step122648⟩, True.intro⟩, step122649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39326 : Forces 14 118 11 [1,6,0,10,0,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step75094
  decide +kernel

theorem step122650 : Forces 14 118 13 [1,6,0,0,10,0,4,0,9,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122651 : Forces 14 118 13 [1,6,12,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x1b2949264a0e3c731458841842082102),(1666,p 0xa52889083873182108)] ?_
  decide +kernel

theorem step171185 : Forces 14 118 15 [1,6,0,12,10,0,4,0,9,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179531 : Forces 14 118 16 [1,6,14,12,10,0,4,0,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step184227 : Forces 14 118 17 [1,6,14,12,10,15,4,0,9,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step184228 : Forces 14 118 17 [1,6,14,12,10,15,4,16,9,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step184229 : Forces 14 118 17 [1,6,14,12,10,15,4,0,9,16,8,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step179532 : Forces 14 118 16 [1,6,14,12,10,15,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step184227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184228⟩, True.intro⟩, step184229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step184230 : Forces 14 118 17 [1,6,14,12,10,0,4,15,9,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184231 : Forces 14 118 17 [1,6,14,12,10,16,4,15,9,0,8,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step184232 : Forces 14 118 17 [1,6,14,12,10,0,4,15,9,16,8,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step179533 : Forces 14 118 16 [1,6,14,12,10,0,4,15,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step184230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179534 : Forces 14 118 16 [1,6,14,12,10,0,4,0,9,15,8,3,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step171186 : Forces 14 118 15 [1,6,14,12,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179532⟩, True.intro⟩, step179533⟩, True.intro⟩, step179534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179535 : Forces 14 118 16 [1,6,0,12,10,14,4,0,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step179536 : Forces 14 118 16 [1,6,15,12,10,14,4,0,9,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step179537 : Forces 14 118 16 [1,6,0,12,10,14,4,15,9,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step179538 : Forces 14 118 16 [1,6,0,12,10,14,4,0,9,15,8,3,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step171187 : Forces 14 118 15 [1,6,0,12,10,14,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179537⟩, True.intro⟩, step179538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179539 : Forces 14 118 16 [1,6,0,12,10,0,4,14,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179540 : Forces 14 118 16 [1,6,15,12,10,0,4,14,9,0,8,3,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step184233 : Forces 14 118 17 [1,6,0,12,10,15,4,14,9,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184234 : Forces 14 118 17 [1,6,16,12,10,15,4,14,9,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 23 ?_
  decide +kernel

theorem step184235 : Forces 14 118 17 [1,6,0,12,10,15,4,14,9,16,8,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step179541 : Forces 14 118 16 [1,6,0,12,10,15,4,14,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step184233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179542 : Forces 14 118 16 [1,6,0,12,10,0,4,14,9,15,8,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step171188 : Forces 14 118 15 [1,6,0,12,10,0,4,14,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179540⟩, True.intro⟩, True.intro⟩, step179541⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171189 : Forces 14 118 15 [1,6,0,12,10,0,4,0,9,14,8,3,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step155484 : Forces 14 118 14 [1,6,0,12,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step171185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171186⟩, True.intro⟩, True.intro⟩, step171187⟩, True.intro⟩, step171188⟩, True.intro⟩, step171189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122652 : Forces 14 118 13 [1,6,0,12,10,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step155484
  decide +kernel

theorem step122653 : Forces 14 118 13 [1,6,0,0,10,12,4,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step122654 : Forces 14 118 13 [1,6,0,0,10,0,4,12,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step122655 : Forces 14 118 13 [1,6,0,0,10,0,4,0,9,12,8,3,2] [] Required := by
  refine priced 10001 [(376,p 0x5ca41c990628f2c518828c2),(422,p 0x54a41c990628f2c518828c2),(94,p 0x4c941c88e628d24418820c2),(235,p 0x4c941c88e628b24418820c2),(141,p 0x4c841c88e62891c318818c2),(47,p 0x4c841c78c62891c318818c2),(93,p 0x21080e63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step75095 : Forces 14 118 12 [1,6,0,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step122650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122651⟩, step122652⟩, True.intro⟩, step122653⟩, True.intro⟩, step122654⟩, True.intro⟩, step122655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39327 : Forces 14 118 11 [1,6,0,0,10,0,4,0,9,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step75095
  decide +kernel

theorem step39328 : Forces 14 118 11 [1,6,0,0,0,10,4,0,9,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x365a924c941c420c3cd24418820c2),(1428,p 0x529444841c59218c6)] ?_
  decide +kernel

theorem step39329 : Forces 14 118 11 [1,6,0,0,0,0,4,10,9,0,8,3,2] [] Required := by
  refine priced 9998 [(256,p 0x366a92354816a39344f2c518828c2),(1282,p 0xb94a48f2cb24318818c2),(2565,p 0x294a1e59218c6)] ?_
  decide +kernel

theorem step39330 : Forces 14 118 11 [1,6,0,0,0,0,4,0,9,10,8,3,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step21082 : Forces 14 118 10 [1,6,0,0,0,0,4,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step39324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39325⟩, step39326⟩, step39327⟩, step39328⟩, True.intro⟩, step39329⟩, True.intro⟩, step39330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21083 : Forces 14 118 10 [1,6,0,0,0,0,4,0,0,9,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839344f2c518828c2),(357,p 0x2a99283913cb24418820c2),(358,p 0x2a99283913cb24318818c2)] ?_
  decide +kernel

theorem step11227 : Forces 14 118 9 [1,6,0,0,0,0,4,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step21076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21077⟩, step21078⟩, step21079⟩, step21080⟩, True.intro⟩, step21081⟩, step21082⟩, step21083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4765 : Forces 14 118 8 [1,0,6,0,0,0,4,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94839344f1883162882),(2,p 0x36daaa9283913cd1083122082),(2,p 0xdaa9a6420e3cd10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
