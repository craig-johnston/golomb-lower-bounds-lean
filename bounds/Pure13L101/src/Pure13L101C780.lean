import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31695 : Forces 13 101 9 [1,3,0,5,6,0,0,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step31696 : Forces 13 101 9 [1,3,8,5,6,0,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 11 ?_
  decide +kernel

theorem step31697 : Forces 13 101 9 [1,3,0,5,6,8,0,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x32caa990730839439c834518828c2),(2,p 0x2a9a239ce),(1,p 0xaa64210)] ?_
  decide +kernel

theorem step122768 : Forces 13 101 11 [1,3,0,5,6,0,8,0,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step122769 : Forces 13 101 11 [1,3,10,5,6,0,8,0,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step122770 : Forces 13 101 11 [1,3,0,5,6,10,8,0,0,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xcb2a928388418420a2c518828c2),(2,p 0xaa64210)] ?_
  decide +kernel

theorem step285571 : Forces 13 101 13 [1,3,0,5,6,0,8,10,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step285572 : Forces 13 101 13 [1,3,12,5,6,0,8,10,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step285573 : Forces 13 101 13 [1,3,0,5,6,12,8,10,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step366705 : Forces 13 101 14 [1,3,0,5,6,0,8,10,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366706 : Forces 13 101 14 [1,3,13,5,6,0,8,10,12,0,7,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step412984 : Forces 13 101 15 [1,3,0,5,6,13,8,10,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412985 : Forces 13 101 15 [1,3,14,5,6,13,8,10,12,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step412986 : Forces 13 101 15 [1,3,0,5,6,13,8,10,12,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step366707 : Forces 13 101 14 [1,3,0,5,6,13,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step412984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366708 : Forces 13 101 14 [1,3,0,5,6,0,8,10,12,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step285574 : Forces 13 101 13 [1,3,0,5,6,0,8,10,12,0,7,2] [] Required := by
  refine splitGap ?_ step366705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366706⟩, True.intro⟩, True.intro⟩, step366707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366709 : Forces 13 101 14 [1,3,0,5,6,0,8,10,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366710 : Forces 13 101 14 [1,3,13,5,6,0,8,10,0,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366711 : Forces 13 101 14 [1,3,0,5,6,13,8,10,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step412987 : Forces 13 101 15 [1,3,0,5,6,0,8,10,13,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step412988 : Forces 13 101 15 [1,3,14,5,6,0,8,10,13,12,7,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step412989 : Forces 13 101 15 [1,3,0,5,6,14,8,10,13,12,7,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step366712 : Forces 13 101 14 [1,3,0,5,6,0,8,10,13,12,7,2] [] Required := by
  refine splitGap ?_ step412987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412988⟩, True.intro⟩, True.intro⟩, step412989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285575 : Forces 13 101 13 [1,3,0,5,6,0,8,10,0,12,7,2] [] Required := by
  refine splitGap ?_ step366709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366710⟩, True.intro⟩, True.intro⟩, step366711⟩, True.intro⟩, True.intro⟩, step366712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196370 : Forces 13 101 12 [1,3,0,5,6,0,8,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step285571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285572⟩, True.intro⟩, True.intro⟩, step285573⟩, True.intro⟩, True.intro⟩, step285574⟩, step285575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122771 : Forces 13 101 11 [1,3,0,5,6,0,8,10,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step196370
  decide +kernel

theorem step285576 : Forces 13 101 13 [1,3,0,5,6,0,8,0,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285577 : Forces 13 101 13 [1,3,12,5,6,0,8,0,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285578 : Forces 13 101 13 [1,3,0,5,6,12,8,0,10,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step366713 : Forces 13 101 14 [1,3,0,5,6,0,8,12,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366714 : Forces 13 101 14 [1,3,13,5,6,0,8,12,10,0,7,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step412990 : Forces 13 101 15 [1,3,0,5,6,13,8,12,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412991 : Forces 13 101 15 [1,3,14,5,6,13,8,12,10,0,7,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step412992 : Forces 13 101 15 [1,3,0,5,6,13,8,12,10,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step366715 : Forces 13 101 14 [1,3,0,5,6,13,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step412990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366716 : Forces 13 101 14 [1,3,0,5,6,0,8,12,10,13,7,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step285579 : Forces 13 101 13 [1,3,0,5,6,0,8,12,10,0,7,2] [] Required := by
  refine splitGap ?_ step366713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366714⟩, True.intro⟩, True.intro⟩, step366715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285580 : Forces 13 101 13 [1,3,0,5,6,0,8,0,10,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step196371 : Forces 13 101 12 [1,3,0,5,6,0,8,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step285576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285577⟩, True.intro⟩, True.intro⟩, step285578⟩, True.intro⟩, step285579⟩, True.intro⟩, step285580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122772 : Forces 13 101 11 [1,3,0,5,6,0,8,0,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step196371
  decide +kernel

theorem step285581 : Forces 13 101 13 [1,3,0,5,6,0,8,0,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285582 : Forces 13 101 13 [1,3,12,5,6,0,8,0,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285583 : Forces 13 101 13 [1,3,0,5,6,12,8,0,0,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step366717 : Forces 13 101 14 [1,3,0,5,6,0,8,12,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366718 : Forces 13 101 14 [1,3,13,5,6,0,8,12,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366719 : Forces 13 101 14 [1,3,0,5,6,13,8,12,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step412993 : Forces 13 101 15 [1,3,0,5,6,0,8,12,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step412994 : Forces 13 101 15 [1,3,14,5,6,0,8,12,13,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step412995 : Forces 13 101 15 [1,3,0,5,6,14,8,12,13,10,7,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step366720 : Forces 13 101 14 [1,3,0,5,6,0,8,12,13,10,7,2] [] Required := by
  refine splitGap ?_ step412993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412994⟩, True.intro⟩, True.intro⟩, step412995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285584 : Forces 13 101 13 [1,3,0,5,6,0,8,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step366717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366718⟩, True.intro⟩, True.intro⟩, step366719⟩, True.intro⟩, True.intro⟩, step366720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285585 : Forces 13 101 13 [1,3,0,5,6,0,8,0,12,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step196372 : Forces 13 101 12 [1,3,0,5,6,0,8,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step285581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285582⟩, True.intro⟩, True.intro⟩, step285583⟩, True.intro⟩, step285584⟩, step285585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122773 : Forces 13 101 11 [1,3,0,5,6,0,8,0,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step196372
  decide +kernel

theorem step67122 : Forces 13 101 10 [1,3,0,5,6,0,8,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step122768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122769⟩, True.intro⟩, True.intro⟩, step122770⟩, True.intro⟩, step122771⟩, step122772⟩, step122773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31698 : Forces 13 101 9 [1,3,0,5,6,0,8,0,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67122
  decide +kernel

theorem step122774 : Forces 13 101 11 [1,3,0,5,6,0,0,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step122775 : Forces 13 101 11 [1,3,10,5,6,0,0,8,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step122776 : Forces 13 101 11 [1,3,0,5,6,10,0,8,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step285586 : Forces 13 101 13 [1,3,0,5,6,0,10,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step285587 : Forces 13 101 13 [1,3,12,5,6,0,10,8,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step285588 : Forces 13 101 13 [1,3,0,5,6,12,10,8,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step366721 : Forces 13 101 14 [1,3,0,5,6,0,10,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366722 : Forces 13 101 14 [1,3,13,5,6,0,10,8,12,0,7,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step412996 : Forces 13 101 15 [1,3,0,5,6,13,10,8,12,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step412997 : Forces 13 101 15 [1,3,14,5,6,13,10,8,12,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412998 : Forces 13 101 15 [1,3,0,5,6,13,10,8,12,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step366723 : Forces 13 101 14 [1,3,0,5,6,13,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step412996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step412997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366724 : Forces 13 101 14 [1,3,0,5,6,0,10,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step285589 : Forces 13 101 13 [1,3,0,5,6,0,10,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step366721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366722⟩, True.intro⟩, True.intro⟩, step366723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366725 : Forces 13 101 14 [1,3,0,5,6,0,10,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366726 : Forces 13 101 14 [1,3,13,5,6,0,10,8,0,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366727 : Forces 13 101 14 [1,3,0,5,6,13,10,8,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step366728 : Forces 13 101 14 [1,3,0,5,6,0,10,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step285590 : Forces 13 101 13 [1,3,0,5,6,0,10,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step366725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366726⟩, True.intro⟩, True.intro⟩, step366727⟩, True.intro⟩, True.intro⟩, step366728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196373 : Forces 13 101 12 [1,3,0,5,6,0,10,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step285586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285587⟩, True.intro⟩, True.intro⟩, step285588⟩, True.intro⟩, True.intro⟩, step285589⟩, step285590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122777 : Forces 13 101 11 [1,3,0,5,6,0,10,8,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step196373
  decide +kernel

theorem step285591 : Forces 13 101 13 [1,3,0,5,6,0,0,8,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step285592 : Forces 13 101 13 [1,3,12,5,6,0,0,8,10,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step285593 : Forces 13 101 13 [1,3,0,5,6,12,0,8,10,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step366729 : Forces 13 101 14 [1,3,0,5,6,0,12,8,10,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366730 : Forces 13 101 14 [1,3,13,5,6,0,12,8,10,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step412999 : Forces 13 101 15 [1,3,0,5,6,13,12,8,10,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413000 : Forces 13 101 15 [1,3,14,5,6,13,12,8,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step413001 : Forces 13 101 15 [1,3,0,5,6,13,12,8,10,14,7,2] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step366731 : Forces 13 101 14 [1,3,0,5,6,13,12,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step412999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366732 : Forces 13 101 14 [1,3,0,5,6,0,12,8,10,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step285594 : Forces 13 101 13 [1,3,0,5,6,0,12,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step366729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366730⟩, True.intro⟩, True.intro⟩, step366731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366733 : Forces 13 101 14 [1,3,0,5,6,0,0,8,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step366734 : Forces 13 101 14 [1,3,13,5,6,0,0,8,10,12,7,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step366735 : Forces 13 101 14 [1,3,0,5,6,13,0,8,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step366736 : Forces 13 101 14 [1,3,0,5,6,0,13,8,10,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step285595 : Forces 13 101 13 [1,3,0,5,6,0,0,8,10,12,7,2] [] Required := by
  refine splitGap ?_ step366733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366734⟩, True.intro⟩, True.intro⟩, step366735⟩, step366736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196374 : Forces 13 101 12 [1,3,0,5,6,0,0,8,10,0,7,2] [] Required := by
  refine splitGap ?_ step285591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285592⟩, True.intro⟩, True.intro⟩, step285593⟩, step285594⟩, True.intro⟩, True.intro⟩, step285595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122778 : Forces 13 101 11 [1,3,0,5,6,0,0,8,10,0,7,2] [] Required := by
  refine advance 3 5 ?_ step196374
  decide +kernel

theorem step285596 : Forces 13 101 13 [1,3,0,5,6,0,0,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step285597 : Forces 13 101 13 [1,3,12,5,6,0,0,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step366737 : Forces 13 101 14 [1,3,0,5,6,12,0,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step366738 : Forces 13 101 14 [1,3,13,5,6,12,0,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step413002 : Forces 13 101 15 [1,3,0,5,6,12,13,8,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413003 : Forces 13 101 15 [1,3,14,5,6,12,13,8,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413004 : Forces 13 101 15 [1,3,0,5,6,12,13,8,14,10,7,2] [] Required := by
  refine collision 5 8 8 12 33 ?_
  decide +kernel

theorem step366739 : Forces 13 101 14 [1,3,0,5,6,12,13,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step413002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366740 : Forces 13 101 14 [1,3,0,5,6,12,0,8,13,10,7,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step285598 : Forces 13 101 13 [1,3,0,5,6,12,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step366737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366739⟩, True.intro⟩, step366740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366741 : Forces 13 101 14 [1,3,0,5,6,0,12,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366742 : Forces 13 101 14 [1,3,13,5,6,0,12,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366743 : Forces 13 101 14 [1,3,0,5,6,13,12,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step413005 : Forces 13 101 15 [1,3,0,5,6,0,12,8,13,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413006 : Forces 13 101 15 [1,3,14,5,6,0,12,8,13,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413007 : Forces 13 101 15 [1,3,0,5,6,14,12,8,13,10,7,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step366744 : Forces 13 101 14 [1,3,0,5,6,0,12,8,13,10,7,2] [] Required := by
  refine splitGap ?_ step413005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413006⟩, True.intro⟩, True.intro⟩, step413007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285599 : Forces 13 101 13 [1,3,0,5,6,0,12,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step366741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366742⟩, True.intro⟩, True.intro⟩, step366743⟩, True.intro⟩, True.intro⟩, step366744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366745 : Forces 13 101 14 [1,3,0,5,6,0,0,8,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step366746 : Forces 13 101 14 [1,3,13,5,6,0,0,8,12,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step366747 : Forces 13 101 14 [1,3,0,5,6,13,0,8,12,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step413008 : Forces 13 101 15 [1,3,0,5,6,0,13,8,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413009 : Forces 13 101 15 [1,3,14,5,6,0,13,8,12,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413010 : Forces 13 101 15 [1,3,0,5,6,14,13,8,12,10,7,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step366748 : Forces 13 101 14 [1,3,0,5,6,0,13,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step413008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413009⟩, True.intro⟩, True.intro⟩, step413010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285600 : Forces 13 101 13 [1,3,0,5,6,0,0,8,12,10,7,2] [] Required := by
  refine splitGap ?_ step366745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366746⟩, True.intro⟩, True.intro⟩, step366747⟩, step366748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196375 : Forces 13 101 12 [1,3,0,5,6,0,0,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step285596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285597⟩, True.intro⟩, True.intro⟩, step285598⟩, step285599⟩, True.intro⟩, step285600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122779 : Forces 13 101 11 [1,3,0,5,6,0,0,8,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step196375
  decide +kernel

theorem step67123 : Forces 13 101 10 [1,3,0,5,6,0,0,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step122774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122775⟩, True.intro⟩, True.intro⟩, step122776⟩, step122777⟩, True.intro⟩, step122778⟩, step122779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31699 : Forces 13 101 9 [1,3,0,5,6,0,0,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67123
  decide +kernel

theorem step122780 : Forces 13 101 11 [1,3,0,5,6,0,0,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step122781 : Forces 13 101 11 [1,3,10,5,6,0,0,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step285601 : Forces 13 101 13 [1,3,0,5,6,10,0,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step285602 : Forces 13 101 13 [1,3,12,5,6,10,0,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step285603 : Forces 13 101 13 [1,3,0,5,6,10,12,0,8,0,7,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a4992907128309414420834618830c2),(770,p 0x32629254941c420c2c518828c2),(2051,p 0xa5284210)] ?_
  decide +kernel

theorem step366749 : Forces 13 101 14 [1,3,0,5,6,10,0,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step366750 : Forces 13 101 14 [1,3,13,5,6,10,0,12,8,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step413011 : Forces 13 101 15 [1,3,0,5,6,10,13,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413012 : Forces 13 101 15 [1,3,14,5,6,10,13,12,8,0,7,2] [] Required := by
  refine collision 2 5 6 8 25 ?_
  decide +kernel

theorem step413013 : Forces 13 101 15 [1,3,0,5,6,10,13,12,8,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step366751 : Forces 13 101 14 [1,3,0,5,6,10,13,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step413011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366752 : Forces 13 101 14 [1,3,0,5,6,10,0,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step285604 : Forces 13 101 13 [1,3,0,5,6,10,0,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step366749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366751⟩, True.intro⟩, True.intro⟩, step366752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285605 : Forces 13 101 13 [1,3,0,5,6,10,0,0,8,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step196376 : Forces 13 101 12 [1,3,0,5,6,10,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step285601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285603⟩, step285604⟩, True.intro⟩, step285605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122782 : Forces 13 101 11 [1,3,0,5,6,10,0,0,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step196376
  decide +kernel

theorem step285606 : Forces 13 101 13 [1,3,0,5,6,0,10,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285607 : Forces 13 101 13 [1,3,12,5,6,0,10,0,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step285608 : Forces 13 101 13 [1,3,0,5,6,12,10,0,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x32629254941c420c2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step366753 : Forces 13 101 14 [1,3,0,5,6,0,10,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366754 : Forces 13 101 14 [1,3,13,5,6,0,10,12,8,0,7,2] [] Required := by
  refine collision 0 4 6 8 22 ?_
  decide +kernel

theorem step413014 : Forces 13 101 15 [1,3,0,5,6,13,10,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413015 : Forces 13 101 15 [1,3,14,5,6,13,10,12,8,0,7,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step413016 : Forces 13 101 15 [1,3,0,5,6,13,10,12,8,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step366755 : Forces 13 101 14 [1,3,0,5,6,13,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step413014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366756 : Forces 13 101 14 [1,3,0,5,6,0,10,12,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step285609 : Forces 13 101 13 [1,3,0,5,6,0,10,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step366753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366754⟩, True.intro⟩, True.intro⟩, step366755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285610 : Forces 13 101 13 [1,3,0,5,6,0,10,0,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step196377 : Forces 13 101 12 [1,3,0,5,6,0,10,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step285606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285607⟩, True.intro⟩, True.intro⟩, step285608⟩, True.intro⟩, step285609⟩, True.intro⟩, step285610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122783 : Forces 13 101 11 [1,3,0,5,6,0,10,0,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step196377
  decide +kernel

theorem step285611 : Forces 13 101 13 [1,3,0,5,6,0,0,10,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step285612 : Forces 13 101 13 [1,3,12,5,6,0,0,10,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step285613 : Forces 13 101 13 [1,3,0,5,6,12,0,10,8,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step366757 : Forces 13 101 14 [1,3,0,5,6,0,12,10,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step366758 : Forces 13 101 14 [1,3,13,5,6,0,12,10,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step413017 : Forces 13 101 15 [1,3,0,5,6,13,12,10,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413018 : Forces 13 101 15 [1,3,14,5,6,13,12,10,8,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step413019 : Forces 13 101 15 [1,3,0,5,6,13,12,10,8,14,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step366759 : Forces 13 101 14 [1,3,0,5,6,13,12,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step413017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366760 : Forces 13 101 14 [1,3,0,5,6,0,12,10,8,13,7,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step285614 : Forces 13 101 13 [1,3,0,5,6,0,12,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step366757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366758⟩, True.intro⟩, True.intro⟩, step366759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285615 : Forces 13 101 13 [1,3,0,5,6,0,0,10,8,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step196378 : Forces 13 101 12 [1,3,0,5,6,0,0,10,8,0,7,2] [] Required := by
  refine splitGap ?_ step285611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285612⟩, True.intro⟩, True.intro⟩, step285613⟩, step285614⟩, True.intro⟩, True.intro⟩, step285615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122784 : Forces 13 101 11 [1,3,0,5,6,0,0,10,8,0,7,2] [] Required := by
  refine advance 3 5 ?_ step196378
  decide +kernel

theorem step122785 : Forces 13 101 11 [1,3,0,5,6,0,0,0,8,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step67124 : Forces 13 101 10 [1,3,0,5,6,0,0,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step122780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122781⟩, True.intro⟩, True.intro⟩, step122782⟩, step122783⟩, step122784⟩, True.intro⟩, step122785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31700 : Forces 13 101 9 [1,3,0,5,6,0,0,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step67124
  decide +kernel

theorem step122786 : Forces 13 101 11 [1,3,0,5,6,0,0,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step122787 : Forces 13 101 11 [1,3,10,5,6,0,0,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step122788 : Forces 13 101 11 [1,3,0,5,6,10,0,0,0,8,7,2] [] Required := by
  refine priced 10000 [(1111,p 0xcaa890730739439c82c518828c2),(3333,p 0x9a239ce),(1112,p 0x4210)] ?_
  decide +kernel

theorem step285616 : Forces 13 101 13 [1,3,0,5,6,0,10,0,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step285617 : Forces 13 101 13 [1,3,12,5,6,0,10,0,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step285618 : Forces 13 101 13 [1,3,0,5,6,12,10,0,0,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x1954941c420c2c518828c2),(2,p 0x264210)] ?_
  decide +kernel

theorem step366761 : Forces 13 101 14 [1,3,0,5,6,0,10,12,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366762 : Forces 13 101 14 [1,3,13,5,6,0,10,12,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413020 : Forces 13 101 15 [1,3,0,5,6,13,10,12,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413021 : Forces 13 101 15 [1,3,14,5,6,13,10,12,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413022 : Forces 13 101 15 [1,3,0,5,6,13,10,12,14,8,7,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step366763 : Forces 13 101 14 [1,3,0,5,6,13,10,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step413020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413023 : Forces 13 101 15 [1,3,0,5,6,0,10,12,13,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413024 : Forces 13 101 15 [1,3,14,5,6,0,10,12,13,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413025 : Forces 13 101 15 [1,3,0,5,6,14,10,12,13,8,7,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step366764 : Forces 13 101 14 [1,3,0,5,6,0,10,12,13,8,7,2] [] Required := by
  refine splitGap ?_ step413023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413024⟩, True.intro⟩, True.intro⟩, step413025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285619 : Forces 13 101 13 [1,3,0,5,6,0,10,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step366761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366762⟩, True.intro⟩, True.intro⟩, step366763⟩, True.intro⟩, True.intro⟩, step366764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285620 : Forces 13 101 13 [1,3,0,5,6,0,10,0,12,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731439882c518828c2),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step196379 : Forces 13 101 12 [1,3,0,5,6,0,10,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step285616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285617⟩, True.intro⟩, True.intro⟩, step285618⟩, True.intro⟩, step285619⟩, step285620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122789 : Forces 13 101 11 [1,3,0,5,6,0,10,0,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step196379
  decide +kernel

theorem step285621 : Forces 13 101 13 [1,3,0,5,6,0,0,10,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step285622 : Forces 13 101 13 [1,3,12,5,6,0,0,10,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step366765 : Forces 13 101 14 [1,3,0,5,6,12,0,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step366766 : Forces 13 101 14 [1,3,13,5,6,12,0,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step366767 : Forces 13 101 14 [1,3,0,5,6,12,13,10,0,8,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step366768 : Forces 13 101 14 [1,3,0,5,6,12,0,10,13,8,7,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step285623 : Forces 13 101 13 [1,3,0,5,6,12,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step366765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366767⟩, True.intro⟩, step366768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366769 : Forces 13 101 14 [1,3,0,5,6,0,12,10,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step366770 : Forces 13 101 14 [1,3,13,5,6,0,12,10,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413026 : Forces 13 101 15 [1,3,0,5,6,13,12,10,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413027 : Forces 13 101 15 [1,3,14,5,6,13,12,10,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413028 : Forces 13 101 15 [1,3,0,5,6,13,12,10,14,8,7,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step366771 : Forces 13 101 14 [1,3,0,5,6,13,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step413026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413029 : Forces 13 101 15 [1,3,0,5,6,0,12,10,13,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413030 : Forces 13 101 15 [1,3,14,5,6,0,12,10,13,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step445833 : Forces 13 101 17 [1,3,0,5,6,14,12,10,13,8,7,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445834 : Forces 13 101 17 [1,3,16,5,6,14,12,10,13,8,7,2] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step436133 : Forces 13 101 16 [1,3,0,5,6,14,12,10,13,8,7,2] [] Required := by
  refine splitGap ?_ step445833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413031 : Forces 13 101 15 [1,3,0,5,6,14,12,10,13,8,7,2] [] Required := by
  refine advance 9 11 ?_ step436133
  decide +kernel

theorem step366772 : Forces 13 101 14 [1,3,0,5,6,0,12,10,13,8,7,2] [] Required := by
  refine splitGap ?_ step413029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413030⟩, True.intro⟩, True.intro⟩, step413031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285624 : Forces 13 101 13 [1,3,0,5,6,0,12,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step366769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366770⟩, True.intro⟩, True.intro⟩, step366771⟩, True.intro⟩, True.intro⟩, step366772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285625 : Forces 13 101 13 [1,3,0,5,6,0,0,10,12,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step196380 : Forces 13 101 12 [1,3,0,5,6,0,0,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step285621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285622⟩, True.intro⟩, True.intro⟩, step285623⟩, step285624⟩, True.intro⟩, step285625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122790 : Forces 13 101 11 [1,3,0,5,6,0,0,10,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step196380
  decide +kernel

theorem step122791 : Forces 13 101 11 [1,3,0,5,6,0,0,0,10,8,7,2] [] Required := by
  refine priced 10001 [(556,p 0x65344731439882c518828c2),(555,p 0x5513c731439882c518828c2),(2778,p 0x89e318c),(555,p 0x2239ce)] ?_
  decide +kernel

theorem step67125 : Forces 13 101 10 [1,3,0,5,6,0,0,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step122786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122787⟩, True.intro⟩, True.intro⟩, step122788⟩, step122789⟩, step122790⟩, step122791⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31701 : Forces 13 101 9 [1,3,0,5,6,0,0,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step67125
  decide +kernel

theorem step14338 : Forces 13 101 8 [1,3,0,5,6,0,0,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step31695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31696⟩, True.intro⟩, True.intro⟩, step31697⟩, step31698⟩, step31699⟩, step31700⟩, step31701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14339 : Forces 13 101 8 [1,3,0,5,0,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step14340 : Forces 13 101 8 [1,3,7,5,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 5001 [(278,p 0xcb2caaa94730f18a40c51852882942),(833,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step14341 : Forces 13 101 8 [1,3,0,5,7,6,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(455,p 0xcb2cb2a92730839441c834618830c2),(454,p 0xcb2caa990730739439c834518828c2),(1818,p 0xcaa9a239ce)] ?_
  decide +kernel

end Pure13L101
