import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step140329 : Forces 13 101 11 [1,4,0,0,0,0,3,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step140330 : Forces 13 101 11 [1,4,10,0,0,0,3,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step217990 : Forces 13 101 12 [1,4,0,10,0,0,3,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step217991 : Forces 13 101 12 [1,4,11,10,0,0,3,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step311132 : Forces 13 101 13 [1,4,0,10,11,0,3,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311133 : Forces 13 101 13 [1,4,12,10,11,0,3,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step311134 : Forces 13 101 13 [1,4,0,10,11,12,3,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311135 : Forces 13 101 13 [1,4,0,10,11,0,3,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217992 : Forces 13 101 12 [1,4,0,10,11,0,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step311132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311133⟩, True.intro⟩, True.intro⟩, step311134⟩, True.intro⟩, step311135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311136 : Forces 13 101 13 [1,4,0,10,0,11,3,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311137 : Forces 13 101 13 [1,4,12,10,0,11,3,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step311138 : Forces 13 101 13 [1,4,0,10,12,11,3,0,7,9,6,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step311139 : Forces 13 101 13 [1,4,0,10,0,11,3,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217993 : Forces 13 101 12 [1,4,0,10,0,11,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step311136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311137⟩, True.intro⟩, step311138⟩, True.intro⟩, True.intro⟩, step311139⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217994 : Forces 13 101 12 [1,4,0,10,0,0,3,11,7,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140331 : Forces 13 101 11 [1,4,0,10,0,0,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step217990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217991⟩, True.intro⟩, step217992⟩, step217993⟩, True.intro⟩, step217994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217995 : Forces 13 101 12 [1,4,0,0,10,0,3,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217996 : Forces 13 101 12 [1,4,11,0,10,0,3,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step311140 : Forces 13 101 13 [1,4,0,11,10,0,3,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311141 : Forces 13 101 13 [1,4,12,11,10,0,3,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step311142 : Forces 13 101 13 [1,4,0,11,10,12,3,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step311143 : Forces 13 101 13 [1,4,0,11,10,0,3,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217997 : Forces 13 101 12 [1,4,0,11,10,0,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step311140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311141⟩, True.intro⟩, True.intro⟩, step311142⟩, True.intro⟩, step311143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217998 : Forces 13 101 12 [1,4,0,0,10,11,3,0,7,9,6,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step217999 : Forces 13 101 12 [1,4,0,0,10,0,3,11,7,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140332 : Forces 13 101 11 [1,4,0,0,10,0,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step217995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217996⟩, step217997⟩, True.intro⟩, step217998⟩, True.intro⟩, step217999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218000 : Forces 13 101 12 [1,4,0,0,0,10,3,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step218001 : Forces 13 101 12 [1,4,11,0,0,10,3,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step311144 : Forces 13 101 13 [1,4,0,11,0,10,3,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311145 : Forces 13 101 13 [1,4,12,11,0,10,3,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step311146 : Forces 13 101 13 [1,4,0,11,12,10,3,0,7,9,6,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step311147 : Forces 13 101 13 [1,4,0,11,0,10,3,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step218002 : Forces 13 101 12 [1,4,0,11,0,10,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step311144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311145⟩, True.intro⟩, step311146⟩, True.intro⟩, True.intro⟩, step311147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218003 : Forces 13 101 12 [1,4,0,0,11,10,3,0,7,9,6,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step218004 : Forces 13 101 12 [1,4,0,0,0,10,3,11,7,9,6,2] [] Required := by
  refine collision 5 8 8 12 24 ?_
  decide +kernel

theorem step140333 : Forces 13 101 11 [1,4,0,0,0,10,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step218000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218001⟩, step218002⟩, step218003⟩, True.intro⟩, True.intro⟩, step218004⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140334 : Forces 13 101 11 [1,4,0,0,0,0,3,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step79774 : Forces 13 101 10 [1,4,0,0,0,0,3,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step140329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140330⟩, step140331⟩, step140332⟩, step140333⟩, True.intro⟩, step140334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79775 : Forces 13 101 10 [1,4,0,0,0,0,3,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step79776 : Forces 13 101 10 [1,4,9,0,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step140335 : Forces 13 101 11 [1,4,0,9,0,0,3,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step140336 : Forces 13 101 11 [1,4,10,9,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step218005 : Forces 13 101 12 [1,4,0,9,10,0,3,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218006 : Forces 13 101 12 [1,4,11,9,10,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step311148 : Forces 13 101 13 [1,4,0,9,10,11,3,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step311149 : Forces 13 101 13 [1,4,12,9,10,11,3,0,0,7,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step311150 : Forces 13 101 13 [1,4,0,9,10,11,3,12,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step311151 : Forces 13 101 13 [1,4,0,9,10,11,3,0,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step218007 : Forces 13 101 12 [1,4,0,9,10,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step311148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311150⟩, step311151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311152 : Forces 13 101 13 [1,4,0,9,10,0,3,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311153 : Forces 13 101 13 [1,4,12,9,10,0,3,11,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x5494a0398c),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step311154 : Forces 13 101 13 [1,4,0,9,10,12,3,11,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311155 : Forces 13 101 13 [1,4,0,9,10,0,3,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step218008 : Forces 13 101 12 [1,4,0,9,10,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step311152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311153⟩, True.intro⟩, True.intro⟩, step311154⟩, True.intro⟩, True.intro⟩, step311155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311156 : Forces 13 101 13 [1,4,0,9,10,0,3,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311157 : Forces 13 101 13 [1,4,12,9,10,0,3,0,11,7,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step311158 : Forces 13 101 13 [1,4,0,9,10,12,3,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311159 : Forces 13 101 13 [1,4,0,9,10,0,3,12,11,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218009 : Forces 13 101 12 [1,4,0,9,10,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step311156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311157⟩, True.intro⟩, True.intro⟩, step311158⟩, True.intro⟩, step311159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140337 : Forces 13 101 11 [1,4,0,9,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step218005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218006⟩, True.intro⟩, True.intro⟩, step218007⟩, True.intro⟩, step218008⟩, step218009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140338 : Forces 13 101 11 [1,4,0,9,0,10,3,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140339 : Forces 13 101 11 [1,4,0,9,0,0,3,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step218010 : Forces 13 101 12 [1,4,0,9,0,0,3,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218011 : Forces 13 101 12 [1,4,11,9,0,0,3,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step311160 : Forces 13 101 13 [1,4,0,9,11,0,3,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311161 : Forces 13 101 13 [1,4,12,9,11,0,3,0,10,7,6,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step311162 : Forces 13 101 13 [1,4,0,9,11,12,3,0,10,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311163 : Forces 13 101 13 [1,4,0,9,11,0,3,12,10,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218012 : Forces 13 101 12 [1,4,0,9,11,0,3,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step311160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311161⟩, True.intro⟩, True.intro⟩, step311162⟩, True.intro⟩, step311163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311164 : Forces 13 101 13 [1,4,0,9,0,11,3,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311165 : Forces 13 101 13 [1,4,12,9,0,11,3,0,10,7,6,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step311166 : Forces 13 101 13 [1,4,0,9,12,11,3,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step311167 : Forces 13 101 13 [1,4,0,9,0,11,3,12,10,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218013 : Forces 13 101 12 [1,4,0,9,0,11,3,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step311164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311165⟩, True.intro⟩, step311166⟩, True.intro⟩, True.intro⟩, step311167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218014 : Forces 13 101 12 [1,4,0,9,0,0,3,11,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140340 : Forces 13 101 11 [1,4,0,9,0,0,3,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step218010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218011⟩, True.intro⟩, step218012⟩, step218013⟩, True.intro⟩, step218014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79777 : Forces 13 101 10 [1,4,0,9,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step140335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140336⟩, True.intro⟩, step140337⟩, step140338⟩, True.intro⟩, step140339⟩, step140340⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140341 : Forces 13 101 11 [1,4,0,0,9,0,3,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140342 : Forces 13 101 11 [1,4,10,0,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step218015 : Forces 13 101 12 [1,4,0,10,9,0,3,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218016 : Forces 13 101 12 [1,4,11,10,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step311168 : Forces 13 101 13 [1,4,0,10,9,11,3,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step311169 : Forces 13 101 13 [1,4,12,10,9,11,3,0,0,7,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x194c841c420c),(1666,p 0x264210),(1667,p 0x4210)] ?_
  decide +kernel

theorem step311170 : Forces 13 101 13 [1,4,0,10,9,11,3,12,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step311171 : Forces 13 101 13 [1,4,0,10,9,11,3,0,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step218017 : Forces 13 101 12 [1,4,0,10,9,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step311168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step311170⟩, step311171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311172 : Forces 13 101 13 [1,4,0,10,9,0,3,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step311173 : Forces 13 101 13 [1,4,12,10,9,0,3,11,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0x5494a0398c),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step311174 : Forces 13 101 13 [1,4,0,10,9,12,3,11,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311175 : Forces 13 101 13 [1,4,0,10,9,0,3,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step218018 : Forces 13 101 12 [1,4,0,10,9,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step311172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311173⟩, True.intro⟩, True.intro⟩, step311174⟩, True.intro⟩, True.intro⟩, step311175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311176 : Forces 13 101 13 [1,4,0,10,9,0,3,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311177 : Forces 13 101 13 [1,4,12,10,9,0,3,0,11,7,6,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step311178 : Forces 13 101 13 [1,4,0,10,9,12,3,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311179 : Forces 13 101 13 [1,4,0,10,9,0,3,12,11,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218019 : Forces 13 101 12 [1,4,0,10,9,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step311176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311177⟩, True.intro⟩, True.intro⟩, step311178⟩, True.intro⟩, step311179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140343 : Forces 13 101 11 [1,4,0,10,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step218015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218016⟩, True.intro⟩, True.intro⟩, step218017⟩, True.intro⟩, step218018⟩, step218019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140344 : Forces 13 101 11 [1,4,0,0,9,10,3,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140345 : Forces 13 101 11 [1,4,0,0,9,0,3,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step218020 : Forces 13 101 12 [1,4,0,0,9,0,3,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218021 : Forces 13 101 12 [1,4,11,0,9,0,3,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step311180 : Forces 13 101 13 [1,4,0,11,9,0,3,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311181 : Forces 13 101 13 [1,4,12,11,9,0,3,0,10,7,6,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step311182 : Forces 13 101 13 [1,4,0,11,9,12,3,0,10,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311183 : Forces 13 101 13 [1,4,0,11,9,0,3,12,10,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218022 : Forces 13 101 12 [1,4,0,11,9,0,3,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step311180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311181⟩, True.intro⟩, True.intro⟩, step311182⟩, True.intro⟩, step311183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218023 : Forces 13 101 12 [1,4,0,0,9,11,3,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step218024 : Forces 13 101 12 [1,4,0,0,9,0,3,11,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140346 : Forces 13 101 11 [1,4,0,0,9,0,3,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step218020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218021⟩, step218022⟩, True.intro⟩, step218023⟩, True.intro⟩, step218024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79778 : Forces 13 101 10 [1,4,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step140341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140342⟩, step140343⟩, True.intro⟩, step140344⟩, True.intro⟩, step140345⟩, step140346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140347 : Forces 13 101 11 [1,4,0,0,0,9,3,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step140348 : Forces 13 101 11 [1,4,10,0,0,9,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step218025 : Forces 13 101 12 [1,4,0,10,0,9,3,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218026 : Forces 13 101 12 [1,4,11,10,0,9,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step421307 : Forces 13 101 15 [1,4,0,10,11,9,3,0,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step421308 : Forces 13 101 15 [1,4,14,10,11,9,3,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0xaa2420e)] ?_
  decide +kernel

theorem step421309 : Forces 13 101 15 [1,4,0,10,11,9,3,14,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421310 : Forces 13 101 15 [1,4,0,10,11,9,3,0,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step382563 : Forces 13 101 14 [1,4,0,10,11,9,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step421307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421309⟩, step421310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311184 : Forces 13 101 13 [1,4,0,10,11,9,3,0,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step382563
  decide +kernel

theorem step218027 : Forces 13 101 12 [1,4,0,10,11,9,3,0,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step311184
  decide +kernel

theorem step218028 : Forces 13 101 12 [1,4,0,10,0,9,3,11,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step421311 : Forces 13 101 15 [1,4,0,10,0,9,3,0,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step421312 : Forces 13 101 15 [1,4,14,10,0,9,3,0,11,7,6,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step421313 : Forces 13 101 15 [1,4,0,10,14,9,3,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step421314 : Forces 13 101 15 [1,4,0,10,0,9,3,14,11,7,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step382564 : Forces 13 101 14 [1,4,0,10,0,9,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step421311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421312⟩, True.intro⟩, step421313⟩, True.intro⟩, True.intro⟩, step421314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311185 : Forces 13 101 13 [1,4,0,10,0,9,3,0,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step382564
  decide +kernel

theorem step218029 : Forces 13 101 12 [1,4,0,10,0,9,3,0,11,7,6,2] [] Required := by
  refine advance 5 7 ?_ step311185
  decide +kernel

theorem step140349 : Forces 13 101 11 [1,4,0,10,0,9,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step218025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218026⟩, True.intro⟩, step218027⟩, True.intro⟩, True.intro⟩, step218028⟩, step218029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140350 : Forces 13 101 11 [1,4,0,0,10,9,3,0,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step140351 : Forces 13 101 11 [1,4,0,0,0,9,3,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step140352 : Forces 13 101 11 [1,4,0,0,0,9,3,0,10,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x842059218c6)] ?_
  decide +kernel

theorem step79779 : Forces 13 101 10 [1,4,0,0,0,9,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step140347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140348⟩, step140349⟩, step140350⟩, True.intro⟩, True.intro⟩, step140351⟩, step140352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140353 : Forces 13 101 11 [1,4,0,0,0,0,3,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step140354 : Forces 13 101 11 [1,4,10,0,0,0,3,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step218030 : Forces 13 101 12 [1,4,0,10,0,0,3,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218031 : Forces 13 101 12 [1,4,11,10,0,0,3,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step421315 : Forces 13 101 15 [1,4,0,10,11,0,3,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447369 : Forces 13 101 17 [1,4,14,10,11,0,3,9,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447370 : Forces 13 101 17 [1,4,14,10,11,16,3,9,0,7,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step447371 : Forces 13 101 17 [1,4,14,10,11,0,3,9,16,7,6,2] [] Required := by
  refine collision 0 4 8 11 29 ?_
  decide +kernel

theorem step439786 : Forces 13 101 16 [1,4,14,10,11,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step447369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447370⟩, True.intro⟩, True.intro⟩, step447371⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421316 : Forces 13 101 15 [1,4,14,10,11,0,3,9,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439786
  decide +kernel

theorem step421317 : Forces 13 101 15 [1,4,0,10,11,14,3,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421318 : Forces 13 101 15 [1,4,0,10,11,0,3,9,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step382565 : Forces 13 101 14 [1,4,0,10,11,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step421315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421316⟩, True.intro⟩, True.intro⟩, step421317⟩, True.intro⟩, True.intro⟩, step421318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311186 : Forces 13 101 13 [1,4,0,10,11,0,3,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step382565
  decide +kernel

theorem step218032 : Forces 13 101 12 [1,4,0,10,11,0,3,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step311186
  decide +kernel

theorem step218033 : Forces 13 101 12 [1,4,0,10,0,11,3,9,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x94a4294a1c318818c2),(6667,p 0x94a4294a)] ?_
  decide +kernel

theorem step218034 : Forces 13 101 12 [1,4,0,10,0,0,3,9,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140355 : Forces 13 101 11 [1,4,0,10,0,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step218030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218031⟩, True.intro⟩, step218032⟩, step218033⟩, True.intro⟩, True.intro⟩, step218034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218035 : Forces 13 101 12 [1,4,0,0,10,0,3,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step218036 : Forces 13 101 12 [1,4,11,0,10,0,3,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step421319 : Forces 13 101 15 [1,4,0,11,10,0,3,9,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step447372 : Forces 13 101 17 [1,4,14,11,10,0,3,9,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step447373 : Forces 13 101 17 [1,4,14,11,10,16,3,9,0,7,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step447374 : Forces 13 101 17 [1,4,14,11,10,0,3,9,16,7,6,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step439787 : Forces 13 101 16 [1,4,14,11,10,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step447372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447373⟩, True.intro⟩, True.intro⟩, step447374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421320 : Forces 13 101 15 [1,4,14,11,10,0,3,9,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step439787
  decide +kernel

theorem step421321 : Forces 13 101 15 [1,4,0,11,10,14,3,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step421322 : Forces 13 101 15 [1,4,0,11,10,0,3,9,14,7,6,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step382566 : Forces 13 101 14 [1,4,0,11,10,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step421319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421320⟩, True.intro⟩, True.intro⟩, step421321⟩, True.intro⟩, True.intro⟩, step421322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311187 : Forces 13 101 13 [1,4,0,11,10,0,3,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step382566
  decide +kernel

theorem step218037 : Forces 13 101 12 [1,4,0,11,10,0,3,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step311187
  decide +kernel

theorem step218038 : Forces 13 101 12 [1,4,0,0,10,11,3,9,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step218039 : Forces 13 101 12 [1,4,0,0,10,0,3,9,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140356 : Forces 13 101 11 [1,4,0,0,10,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step218035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218036⟩, step218037⟩, True.intro⟩, step218038⟩, True.intro⟩, True.intro⟩, step218039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140357 : Forces 13 101 11 [1,4,0,0,0,10,3,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140358 : Forces 13 101 11 [1,4,0,0,0,0,3,9,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step79780 : Forces 13 101 10 [1,4,0,0,0,0,3,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step140353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140354⟩, step140355⟩, step140356⟩, step140357⟩, True.intro⟩, True.intro⟩, step140358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140359 : Forces 13 101 11 [1,4,0,0,0,0,3,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step140360 : Forces 13 101 11 [1,4,10,0,0,0,3,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step218040 : Forces 13 101 12 [1,4,0,10,0,0,3,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218041 : Forces 13 101 12 [1,4,11,10,0,0,3,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step311188 : Forces 13 101 13 [1,4,0,10,11,0,3,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311189 : Forces 13 101 13 [1,4,12,10,11,0,3,0,9,7,6,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step311190 : Forces 13 101 13 [1,4,0,10,11,12,3,0,9,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311191 : Forces 13 101 13 [1,4,0,10,11,0,3,12,9,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218042 : Forces 13 101 12 [1,4,0,10,11,0,3,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step311188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311189⟩, True.intro⟩, True.intro⟩, step311190⟩, True.intro⟩, step311191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311192 : Forces 13 101 13 [1,4,0,10,0,11,3,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step311193 : Forces 13 101 13 [1,4,12,10,0,11,3,0,9,7,6,2] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step311194 : Forces 13 101 13 [1,4,0,10,12,11,3,0,9,7,6,2] [] Required := by
  refine collision 3 5 8 11 22 ?_
  decide +kernel

theorem step311195 : Forces 13 101 13 [1,4,0,10,0,11,3,12,9,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218043 : Forces 13 101 12 [1,4,0,10,0,11,3,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step311192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311193⟩, True.intro⟩, step311194⟩, True.intro⟩, True.intro⟩, step311195⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218044 : Forces 13 101 12 [1,4,0,10,0,0,3,11,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140361 : Forces 13 101 11 [1,4,0,10,0,0,3,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step218040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218041⟩, True.intro⟩, step218042⟩, step218043⟩, True.intro⟩, step218044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218045 : Forces 13 101 12 [1,4,0,0,10,0,3,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step218046 : Forces 13 101 12 [1,4,11,0,10,0,3,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step311196 : Forces 13 101 13 [1,4,0,11,10,0,3,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311197 : Forces 13 101 13 [1,4,12,11,10,0,3,0,9,7,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step311198 : Forces 13 101 13 [1,4,0,11,10,12,3,0,9,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step311199 : Forces 13 101 13 [1,4,0,11,10,0,3,12,9,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step218047 : Forces 13 101 12 [1,4,0,11,10,0,3,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step311196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311197⟩, True.intro⟩, True.intro⟩, step311198⟩, True.intro⟩, step311199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218048 : Forces 13 101 12 [1,4,0,0,10,11,3,0,9,7,6,2] [] Required := by
  refine collision 4 7 8 12 24 ?_
  decide +kernel

theorem step218049 : Forces 13 101 12 [1,4,0,0,10,0,3,11,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140362 : Forces 13 101 11 [1,4,0,0,10,0,3,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step218045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218046⟩, step218047⟩, True.intro⟩, step218048⟩, True.intro⟩, step218049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140363 : Forces 13 101 11 [1,4,0,0,0,10,3,0,9,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step140364 : Forces 13 101 11 [1,4,0,0,0,0,3,10,9,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step79781 : Forces 13 101 10 [1,4,0,0,0,0,3,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step140359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140360⟩, step140361⟩, step140362⟩, step140363⟩, True.intro⟩, step140364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37921 : Forces 13 101 9 [1,4,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step79775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79776⟩, step79777⟩, step79778⟩, step79779⟩, True.intro⟩, step79780⟩, step79781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16969 : Forces 13 101 8 [1,4,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step37921
  decide +kernel

theorem step3053 : Forces 13 101 6 [1,0,4,0,0,0,3,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f1483162882),(1,p 0x32cb299283913cd1083122082),(1,p 0xcb29a6420e3cd14840e1882)] ?_
  decide +kernel

end Pure13L101
