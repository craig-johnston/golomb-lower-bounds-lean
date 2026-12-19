import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28595 : Forces 14 118 11 [1,3,8,0,0,0,5,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step28596 : Forces 14 118 11 [1,3,8,10,0,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xdaa52924c941c79a2948),(1,p 0x17294a1a294a)] ?_
  decide +kernel

theorem step135594 : Forces 14 118 14 [1,3,8,0,10,0,5,0,6,0,0,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step135595 : Forces 14 118 14 [1,3,8,13,10,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step162191 : Forces 14 118 15 [1,3,8,0,10,13,5,0,6,0,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step162192 : Forces 14 118 15 [1,3,8,14,10,13,5,0,6,0,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x6d52949264a0e)] ?_
  decide +kernel

theorem step162193 : Forces 14 118 15 [1,3,8,0,10,13,5,14,6,0,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x1b5ca52458841842082102),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step174297 : Forces 14 118 16 [1,3,8,0,10,13,5,0,6,14,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174298 : Forces 14 118 16 [1,3,8,15,10,13,5,0,6,14,0,7,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step174299 : Forces 14 118 16 [1,3,8,0,10,13,5,15,6,14,0,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step181128 : Forces 14 118 17 [1,3,8,0,10,13,5,0,6,14,15,7,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step181129 : Forces 14 118 17 [1,3,8,16,10,13,5,0,6,14,15,7,2] [] Required := by
  refine collision 2 4 10 13 24 ?_
  decide +kernel

theorem step181130 : Forces 14 118 17 [1,3,8,0,10,13,5,16,6,14,15,7,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step174300 : Forces 14 118 16 [1,3,8,0,10,13,5,0,6,14,15,7,2] [] Required := by
  refine splitGap ?_ step181128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162194 : Forces 14 118 15 [1,3,8,0,10,13,5,0,6,14,0,7,2] [] Required := by
  refine splitGap ?_ step174297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174299⟩, True.intro⟩, True.intro⟩, step174300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162195 : Forces 14 118 15 [1,3,8,0,10,13,5,0,6,0,14,7,2] [] Required := by
  refine collision 4 6 10 13 23 ?_
  decide +kernel

theorem step135596 : Forces 14 118 14 [1,3,8,0,10,13,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step162191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162192⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162193⟩, True.intro⟩, step162194⟩, step162195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162196 : Forces 14 118 15 [1,3,8,0,10,0,5,13,6,0,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step162197 : Forces 14 118 15 [1,3,8,14,10,0,5,13,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step162198 : Forces 14 118 15 [1,3,8,0,10,14,5,13,6,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step174301 : Forces 14 118 16 [1,3,8,0,10,0,5,13,6,14,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step174302 : Forces 14 118 16 [1,3,8,15,10,0,5,13,6,14,0,7,2] [] Required := by
  refine collision 2 5 7 10 33 ?_
  decide +kernel

theorem step174303 : Forces 14 118 16 [1,3,8,0,10,15,5,13,6,14,0,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step174304 : Forces 14 118 16 [1,3,8,0,10,0,5,13,6,14,15,7,2] [] Required := by
  refine collision 6 9 10 13 24 ?_
  decide +kernel

theorem step162199 : Forces 14 118 15 [1,3,8,0,10,0,5,13,6,14,0,7,2] [] Required := by
  refine splitGap ?_ step174301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174302⟩, True.intro⟩, step174303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162200 : Forces 14 118 15 [1,3,8,0,10,0,5,13,6,0,14,7,2] [] Required := by
  refine priced 5 [(1,p 0x2e52923c731458841842082102),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step135597 : Forces 14 118 14 [1,3,8,0,10,0,5,13,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step162196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162197⟩, True.intro⟩, step162198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162199⟩, step162200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162201 : Forces 14 118 15 [1,3,8,0,10,0,5,0,6,13,0,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step162202 : Forces 14 118 15 [1,3,8,14,10,0,5,0,6,13,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xd96b51325071e318a)] ?_
  decide +kernel

theorem step162203 : Forces 14 118 15 [1,3,8,0,10,14,5,0,6,13,0,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step162204 : Forces 14 118 15 [1,3,8,0,10,0,5,14,6,13,0,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step162205 : Forces 14 118 15 [1,3,8,0,10,0,5,0,6,13,14,7,2] [] Required := by
  refine priced 9 [(1,p 0x2a520e4c731468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step135598 : Forces 14 118 14 [1,3,8,0,10,0,5,0,6,13,0,7,2] [] Required := by
  refine splitGap ?_ step162201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162202⟩, True.intro⟩, step162203⟩, True.intro⟩, step162204⟩, True.intro⟩, True.intro⟩, step162205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162206 : Forces 14 118 15 [1,3,8,0,10,0,5,0,6,0,13,7,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step162207 : Forces 14 118 15 [1,3,8,14,10,0,5,0,6,0,13,7,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step162208 : Forces 14 118 15 [1,3,8,0,10,14,5,0,6,0,13,7,2] [] Required := by
  refine priced 5 [(1,p 0x2e52924c941c58841842082102),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step162209 : Forces 14 118 15 [1,3,8,0,10,0,5,14,6,0,13,7,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step162210 : Forces 14 118 15 [1,3,8,0,10,0,5,0,6,14,13,7,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step135599 : Forces 14 118 14 [1,3,8,0,10,0,5,0,6,0,13,7,2] [] Required := by
  refine splitGap ?_ step162206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162207⟩, True.intro⟩, step162208⟩, True.intro⟩, step162209⟩, True.intro⟩, step162210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92059 : Forces 14 118 13 [1,3,8,0,10,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step135594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135595⟩, True.intro⟩, step135596⟩, True.intro⟩, step135597⟩, True.intro⟩, step135598⟩, step135599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52739 : Forces 14 118 12 [1,3,8,0,10,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 0 3 ?_ step92059
  decide +kernel

theorem step28597 : Forces 14 118 11 [1,3,8,0,10,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step52739
  decide +kernel

theorem step28598 : Forces 14 118 11 [1,3,8,0,0,10,5,0,6,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step28599 : Forces 14 118 11 [1,3,8,0,0,0,5,10,6,0,0,7,2] [] Required := by
  refine priced 10001 [(833,p 0x6db2d4914a40a51c99e58841842082102),(834,p 0x1b54a52479a58841842082102),(833,p 0x1754a5247962108),(833,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step28600 : Forces 14 118 11 [1,3,8,0,0,0,5,0,6,10,0,7,2] [] Required := by
  refine priced 10003 [(1053,p 0x6cd5a86ad254a41c99e68a41852082902),(526,p 0x5ad64c841c7962108),(1053,p 0x1a294a)] ?_
  decide +kernel

theorem step28601 : Forces 14 118 11 [1,3,8,0,0,0,5,0,6,0,10,7,2] [] Required := by
  refine priced 10001 [(1860,p 0x2e52924c941c79a58841842082102),(233,p 0x2e52924c941c79a2108),(233,p 0x2e52924c941c7962108),(232,p 0x52944c841c7962108),(2791,p 0x294a1a294a)] ?_
  decide +kernel

theorem step15232 : Forces 14 118 10 [1,3,8,0,0,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step28595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28596⟩, step28597⟩, step28598⟩, True.intro⟩, step28599⟩, True.intro⟩, step28600⟩, step28601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7364 : Forces 14 118 9 [1,3,8,0,0,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15232
  decide +kernel

theorem step28602 : Forces 14 118 11 [1,3,0,8,0,0,5,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28603 : Forces 14 118 11 [1,3,10,8,0,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 10004 [(435,p 0x6db35492a520e4d11ca40e51872883942),(1522,p 0xdae52924c941c7962948)] ?_
  decide +kernel

theorem step28604 : Forces 14 118 11 [1,3,0,8,10,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step52740 : Forces 14 118 12 [1,3,0,8,0,10,5,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52741 : Forces 14 118 12 [1,3,11,8,0,10,5,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52742 : Forces 14 118 12 [1,3,0,8,11,10,5,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(286,p 0x36d9aa49b2d071483094144a083c718838c2),(571,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step92060 : Forces 14 118 13 [1,3,0,8,0,10,5,11,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step92061 : Forces 14 118 13 [1,3,12,8,0,10,5,11,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step92062 : Forces 14 118 13 [1,3,0,8,12,10,5,11,6,0,0,7,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step92063 : Forces 14 118 13 [1,3,0,8,0,10,5,11,6,12,0,7,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad42d692239482c518828c2),(392,p 0x366ad42d6922394824418820c2),(196,p 0x1b356a22394824418820c2),(785,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step135600 : Forces 14 118 14 [1,3,0,8,0,10,5,11,6,0,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135601 : Forces 14 118 14 [1,3,13,8,0,10,5,11,6,0,12,7,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step135602 : Forces 14 118 14 [1,3,0,8,13,10,5,11,6,0,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step135603 : Forces 14 118 14 [1,3,0,8,0,10,5,11,6,13,12,7,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step92064 : Forces 14 118 13 [1,3,0,8,0,10,5,11,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step135600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135601⟩, True.intro⟩, step135602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52743 : Forces 14 118 12 [1,3,0,8,0,10,5,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step92060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92061⟩, True.intro⟩, step92062⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92063⟩, step92064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52744 : Forces 14 118 12 [1,3,0,8,0,10,5,0,6,11,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e25061e39482c518828c2)] ?_
  decide +kernel

theorem step92065 : Forces 14 118 13 [1,3,0,8,0,10,5,0,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92066 : Forces 14 118 13 [1,3,12,8,0,10,5,0,6,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step92067 : Forces 14 118 13 [1,3,0,8,12,10,5,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step92068 : Forces 14 118 13 [1,3,0,8,0,10,5,12,6,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step92069 : Forces 14 118 13 [1,3,0,8,0,10,5,0,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52745 : Forces 14 118 12 [1,3,0,8,0,10,5,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step92065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92066⟩, True.intro⟩, step92067⟩, True.intro⟩, True.intro⟩, step92068⟩, True.intro⟩, step92069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28605 : Forces 14 118 11 [1,3,0,8,0,10,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step52740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52741⟩, True.intro⟩, step52742⟩, True.intro⟩, True.intro⟩, step52743⟩, True.intro⟩, step52744⟩, step52745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52746 : Forces 14 118 12 [1,3,0,8,0,0,5,10,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step52747 : Forces 14 118 12 [1,3,11,8,0,0,5,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step52748 : Forces 14 118 12 [1,3,0,8,11,0,5,10,6,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x36d9aa48b520528e4c831439882c518828c2),(741,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step52749 : Forces 14 118 12 [1,3,0,8,0,11,5,10,6,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step52750 : Forces 14 118 12 [1,3,0,8,0,0,5,10,6,11,0,7,2] [] Required := by
  refine priced 10002 [(632,p 0x1b356a1ab48b5a0aa241482c518828c2),(288,p 0xd9ab50b5a499e31482c518828c2),(172,p 0xd9ab50b5a489a294824418820c2),(115,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step92070 : Forces 14 118 13 [1,3,0,8,0,0,5,10,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step92071 : Forces 14 118 13 [1,3,12,8,0,0,5,10,6,0,11,7,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step92072 : Forces 14 118 13 [1,3,0,8,12,0,5,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step135604 : Forces 14 118 14 [1,3,0,8,0,12,5,10,6,0,11,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135605 : Forces 14 118 14 [1,3,13,8,0,12,5,10,6,0,11,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step135606 : Forces 14 118 14 [1,3,0,8,13,12,5,10,6,0,11,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step135607 : Forces 14 118 14 [1,3,0,8,0,12,5,10,6,13,11,7,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step92073 : Forces 14 118 13 [1,3,0,8,0,12,5,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step135604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135605⟩, True.intro⟩, step135606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92074 : Forces 14 118 13 [1,3,0,8,0,0,5,10,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52751 : Forces 14 118 12 [1,3,0,8,0,0,5,10,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step92070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92071⟩, True.intro⟩, step92072⟩, step92073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92074⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28606 : Forces 14 118 11 [1,3,0,8,0,0,5,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step52746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52747⟩, True.intro⟩, step52748⟩, step52749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52750⟩, step52751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28607 : Forces 14 118 11 [1,3,0,8,0,0,5,0,6,10,0,7,2] [] Required := by
  refine priced 10000 [(556,p 0x6cd5a86ad25ca41c99e39482c518828c2),(555,p 0x6cd5a862d254a41c99e39482c518828c2),(556,p 0x8420318c)] ?_
  decide +kernel

theorem step52752 : Forces 14 118 12 [1,3,0,8,0,0,5,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step52753 : Forces 14 118 12 [1,3,11,8,0,0,5,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step52754 : Forces 14 118 12 [1,3,0,8,11,0,5,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step92075 : Forces 14 118 13 [1,3,0,8,0,11,5,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step92076 : Forces 14 118 13 [1,3,12,8,0,11,5,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step135608 : Forces 14 118 14 [1,3,0,8,12,11,5,0,6,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135609 : Forces 14 118 14 [1,3,13,8,12,11,5,0,6,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135610 : Forces 14 118 14 [1,3,0,8,12,11,5,13,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step135611 : Forces 14 118 14 [1,3,0,8,12,11,5,0,6,13,10,7,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step92077 : Forces 14 118 13 [1,3,0,8,12,11,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step135608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135610⟩, True.intro⟩, step135611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92078 : Forces 14 118 13 [1,3,0,8,0,11,5,12,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step92079 : Forces 14 118 13 [1,3,0,8,0,11,5,0,6,12,10,7,2] [] Required := by
  refine priced 25 [(1,p 0x2a520e25062239482c418820c2),(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step52755 : Forces 14 118 12 [1,3,0,8,0,11,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step92075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92076⟩, True.intro⟩, step92077⟩, True.intro⟩, True.intro⟩, step92078⟩, True.intro⟩, step92079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52756 : Forces 14 118 12 [1,3,0,8,0,0,5,11,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step52757 : Forces 14 118 12 [1,3,0,8,0,0,5,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28608 : Forces 14 118 11 [1,3,0,8,0,0,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step52752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52753⟩, True.intro⟩, step52754⟩, step52755⟩, True.intro⟩, step52756⟩, True.intro⟩, step52757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15233 : Forces 14 118 10 [1,3,0,8,0,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step28602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28603⟩, True.intro⟩, step28604⟩, step28605⟩, True.intro⟩, step28606⟩, True.intro⟩, step28607⟩, step28608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7365 : Forces 14 118 9 [1,3,0,8,0,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15233
  decide +kernel

theorem step28609 : Forces 14 118 11 [1,3,0,0,8,0,5,0,6,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step52758 : Forces 14 118 12 [1,3,10,0,8,0,5,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step52759 : Forces 14 118 12 [1,3,10,11,8,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(376,p 0x6db35492e520e4c83143988),(422,p 0x6db31492a520e4c83143988),(94,p 0x6db2d49264a0e4473143188),(235,p 0x36c94a493250722398a),(141,p 0x36b94a493210722398a),(47,p 0xd94a51321071e318a),(93,p 0xd94a508420398c),(47,p 0xb5ac318c)] ?_
  decide +kernel

theorem step92080 : Forces 14 118 13 [1,3,10,0,8,11,5,0,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step92081 : Forces 14 118 13 [1,3,10,12,8,11,5,0,6,0,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a),(2,p 0xdb6529254941c420c),(2,p 0x1b294a26420e)] ?_
  decide +kernel

theorem step92082 : Forces 14 118 13 [1,3,10,0,8,11,5,12,6,0,0,7,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242908),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step174305 : Forces 14 118 16 [1,3,10,0,8,11,5,0,6,12,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step174306 : Forces 14 118 16 [1,3,10,15,8,11,5,0,6,12,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab49729071483094144208)] ?_
  decide +kernel

theorem step174307 : Forces 14 118 16 [1,3,10,0,8,11,5,15,6,12,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step174308 : Forces 14 118 16 [1,3,10,0,8,11,5,0,6,12,15,7,2] [] Required := by
  refine collision 4 7 10 13 24 ?_
  decide +kernel

theorem step162211 : Forces 14 118 15 [1,3,10,0,8,11,5,0,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step174305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174307⟩, True.intro⟩, True.intro⟩, step174308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135612 : Forces 14 118 14 [1,3,10,0,8,11,5,0,6,12,0,7,2] [] Required := by
  refine advance 0 3 ?_ step162211
  decide +kernel

theorem step92083 : Forces 14 118 13 [1,3,10,0,8,11,5,0,6,12,0,7,2] [] Required := by
  refine advance 1 3 ?_ step135612
  decide +kernel

theorem step92084 : Forces 14 118 13 [1,3,10,0,8,11,5,0,6,0,12,7,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step52760 : Forces 14 118 12 [1,3,10,0,8,11,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step92080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92082⟩, True.intro⟩, step92083⟩, step92084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92085 : Forces 14 118 13 [1,3,10,0,8,0,5,11,6,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step92086 : Forces 14 118 13 [1,3,10,12,8,0,5,11,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step92087 : Forces 14 118 13 [1,3,10,0,8,12,5,11,6,0,0,7,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step92088 : Forces 14 118 13 [1,3,10,0,8,0,5,11,6,12,0,7,2] [] Required := by
  refine priced 10003 [(513,p 0xd9ab50d5a45ad054931478a41852082902),(256,p 0xd9ab50d5a45ad04c831478a41852082902),(257,p 0x6cd5a86ad24c831468a41852082902)] ?_
  decide +kernel

theorem step92089 : Forces 14 118 13 [1,3,10,0,8,0,5,11,6,0,12,7,2] [] Required := by
  refine priced 9999 [(270,p 0xd9aa48b520528e4c831458a41852082902),(1081,p 0x2a52923c631458841842082102),(2433,p 0xa94a4873182108)] ?_
  decide +kernel

theorem step52761 : Forces 14 118 12 [1,3,10,0,8,0,5,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step92085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92086⟩, True.intro⟩, step92087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92088⟩, step92089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92090 : Forces 14 118 13 [1,3,10,0,8,0,5,0,6,11,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step92091 : Forces 14 118 13 [1,3,10,12,8,0,5,0,6,11,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step92092 : Forces 14 118 13 [1,3,10,0,8,12,5,0,6,11,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step92093 : Forces 14 118 13 [1,3,10,0,8,0,5,12,6,11,0,7,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step92094 : Forces 14 118 13 [1,3,10,0,8,0,5,0,6,11,12,7,2] [] Required := by
  refine priced 10003 [(1053,p 0x2a520e4c731468a41852082902),(526,p 0x26420e3c63142108),(1053,p 0x318c)] ?_
  decide +kernel

theorem step52762 : Forces 14 118 12 [1,3,10,0,8,0,5,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step92090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92091⟩, True.intro⟩, step92092⟩, True.intro⟩, step92093⟩, True.intro⟩, True.intro⟩, step92094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92095 : Forces 14 118 13 [1,3,10,0,8,0,5,0,6,0,11,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step92096 : Forces 14 118 13 [1,3,10,12,8,0,5,0,6,0,11,7,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step92097 : Forces 14 118 13 [1,3,10,0,8,12,5,0,6,0,11,7,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step92098 : Forces 14 118 13 [1,3,10,0,8,0,5,12,6,0,11,7,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step92099 : Forces 14 118 13 [1,3,10,0,8,0,5,0,6,12,11,7,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52763 : Forces 14 118 12 [1,3,10,0,8,0,5,0,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step92095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92096⟩, True.intro⟩, step92097⟩, True.intro⟩, step92098⟩, True.intro⟩, step92099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28610 : Forces 14 118 11 [1,3,10,0,8,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step52758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52759⟩, True.intro⟩, step52760⟩, True.intro⟩, step52761⟩, True.intro⟩, step52762⟩, step52763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28611 : Forces 14 118 11 [1,3,0,10,8,0,5,0,6,0,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x6db35492a520e4c831439882c518828c2),(370,p 0x6db2d492a4a0e4c831439882c518828c2),(370,p 0xb5ac4210)] ?_
  decide +kernel

theorem step52764 : Forces 14 118 12 [1,3,0,0,8,10,5,0,6,0,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step52765 : Forces 14 118 12 [1,3,11,0,8,10,5,0,6,0,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52766 : Forces 14 118 12 [1,3,0,11,8,10,5,0,6,0,0,7,2] [] Required := by
  refine priced 10001 [(286,p 0x36d9aa49b2d071483094144a083c718838c2),(571,p 0x1b6cd524a948389418420a34518828c2)] ?_
  decide +kernel

theorem step52767 : Forces 14 118 12 [1,3,0,0,8,10,5,11,6,0,0,7,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step52768 : Forces 14 118 12 [1,3,0,0,8,10,5,0,6,11,0,7,2] [] Required := by
  refine priced 10002 [(323,p 0x366ad435692a520e250612828f2c518828c2),(645,p 0x366ad435692a520e250610828f2c518828c2),(322,p 0x6cb5a899083891c318818c2)] ?_
  decide +kernel

theorem step52769 : Forces 14 118 12 [1,3,0,0,8,10,5,0,6,0,11,7,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step28612 : Forces 14 118 11 [1,3,0,0,8,10,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step52764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52765⟩, step52766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52767⟩, True.intro⟩, step52768⟩, step52769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28613 : Forces 14 118 11 [1,3,0,0,8,0,5,10,6,0,0,7,2] [] Required := by
  refine priced 9999 [(769,p 0x6db354916a40a51c992628f2c518828c2),(257,p 0x1b54a52478c628b24418820c2),(512,p 0x1b54a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step28614 : Forces 14 118 11 [1,3,0,0,8,0,5,0,6,10,0,7,2] [] Required := by
  refine priced 41 [(1,p 0x6cd5a86ad25ca41c992628f2c518828c2),(3,p 0x6cd5a86ad254a41c990628f2c518828c2),(1,p 0x365ad44c841c78e62891c318818c2)] ?_
  decide +kernel

theorem step52770 : Forces 14 118 12 [1,3,0,0,8,0,5,0,6,0,10,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step92100 : Forces 14 118 13 [1,3,11,0,8,0,5,0,6,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step92101 : Forces 14 118 13 [1,3,11,12,8,0,5,0,6,0,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b2d492a4a0e4473143188),(1,p 0xb94a49325071e398a)] ?_
  decide +kernel

theorem step92102 : Forces 14 118 13 [1,3,11,0,8,12,5,0,6,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step92103 : Forces 14 118 13 [1,3,11,0,8,0,5,12,6,0,10,7,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step92104 : Forces 14 118 13 [1,3,11,0,8,0,5,0,6,12,10,7,2] [] Required := by
  refine priced 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step52771 : Forces 14 118 12 [1,3,11,0,8,0,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step92100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step92101⟩, True.intro⟩, step92102⟩, True.intro⟩, step92103⟩, True.intro⟩, step92104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52772 : Forces 14 118 12 [1,3,0,11,8,0,5,0,6,0,10,7,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step52773 : Forces 14 118 12 [1,3,0,0,8,11,5,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step52774 : Forces 14 118 12 [1,3,0,0,8,0,5,11,6,0,10,7,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step52775 : Forces 14 118 12 [1,3,0,0,8,0,5,0,6,11,10,7,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28615 : Forces 14 118 11 [1,3,0,0,8,0,5,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step52770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52771⟩, step52772⟩, True.intro⟩, step52773⟩, True.intro⟩, step52774⟩, True.intro⟩, step52775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15234 : Forces 14 118 10 [1,3,0,0,8,0,5,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step28609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28610⟩, step28611⟩, True.intro⟩, step28612⟩, True.intro⟩, step28613⟩, True.intro⟩, step28614⟩, step28615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7366 : Forces 14 118 9 [1,3,0,0,8,0,5,0,6,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15234
  decide +kernel

end Pure14L118
