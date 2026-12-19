import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32694 : Forces 14 118 11 [1,3,0,9,0,0,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step32695 : Forces 14 118 11 [1,3,10,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step61884 : Forces 14 118 12 [1,3,0,9,10,0,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step61885 : Forces 14 118 12 [1,3,11,9,10,0,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107225 : Forces 14 118 13 [1,3,0,9,10,11,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step107226 : Forces 14 118 13 [1,3,12,9,10,11,0,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step146707 : Forces 14 118 14 [1,3,0,9,10,11,12,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146708 : Forces 14 118 14 [1,3,13,9,10,11,12,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step146709 : Forces 14 118 14 [1,3,0,9,10,11,12,6,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146710 : Forces 14 118 14 [1,3,0,9,10,11,12,6,8,0,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107227 : Forces 14 118 13 [1,3,0,9,10,11,12,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146709⟩, step146710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107228 : Forces 14 118 13 [1,3,0,9,10,11,0,6,8,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107229 : Forces 14 118 13 [1,3,0,9,10,11,0,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61886 : Forces 14 118 12 [1,3,0,9,10,11,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107227⟩, True.intro⟩, True.intro⟩, step107228⟩, step107229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107230 : Forces 14 118 13 [1,3,0,9,10,0,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107231 : Forces 14 118 13 [1,3,12,9,10,0,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step146711 : Forces 14 118 14 [1,3,0,9,10,12,11,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146712 : Forces 14 118 14 [1,3,13,9,10,12,11,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step146713 : Forces 14 118 14 [1,3,0,9,10,12,11,6,8,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step176826 : Forces 14 118 16 [1,3,0,9,10,12,11,6,8,0,13,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176827 : Forces 14 118 16 [1,3,15,9,10,12,11,6,8,0,13,5,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step176828 : Forces 14 118 16 [1,3,0,9,10,12,11,6,8,15,13,5,2] [] Required := by
  refine collision 4 7 9 12 33 ?_
  decide +kernel

theorem step166674 : Forces 14 118 15 [1,3,0,9,10,12,11,6,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step176826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146714 : Forces 14 118 14 [1,3,0,9,10,12,11,6,8,0,13,5,2] [] Required := by
  refine advance 7 9 ?_ step166674
  decide +kernel

theorem step107232 : Forces 14 118 13 [1,3,0,9,10,12,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146713⟩, step146714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146715 : Forces 14 118 14 [1,3,0,9,10,0,11,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146716 : Forces 14 118 14 [1,3,13,9,10,0,11,6,8,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step146717 : Forces 14 118 14 [1,3,0,9,10,13,11,6,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146718 : Forces 14 118 14 [1,3,0,9,10,0,11,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107233 : Forces 14 118 13 [1,3,0,9,10,0,11,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146716⟩, True.intro⟩, True.intro⟩, step146717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107234 : Forces 14 118 13 [1,3,0,9,10,0,11,6,8,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step61887 : Forces 14 118 12 [1,3,0,9,10,0,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107231⟩, True.intro⟩, True.intro⟩, step107232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107233⟩, step107234⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61888 : Forces 14 118 12 [1,3,0,9,10,0,0,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step107235 : Forces 14 118 13 [1,3,0,9,10,0,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107236 : Forces 14 118 13 [1,3,12,9,10,0,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146719 : Forces 14 118 14 [1,3,0,9,10,12,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146720 : Forces 14 118 14 [1,3,13,9,10,12,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146721 : Forces 14 118 14 [1,3,0,9,10,12,13,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step146722 : Forces 14 118 14 [1,3,0,9,10,12,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107237 : Forces 14 118 13 [1,3,0,9,10,12,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146721⟩, True.intro⟩, True.intro⟩, step146722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107238 : Forces 14 118 13 [1,3,0,9,10,0,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107239 : Forces 14 118 13 [1,3,0,9,10,0,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step61889 : Forces 14 118 12 [1,3,0,9,10,0,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107236⟩, True.intro⟩, True.intro⟩, step107237⟩, step107238⟩, True.intro⟩, True.intro⟩, step107239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32696 : Forces 14 118 11 [1,3,0,9,10,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61885⟩, True.intro⟩, True.intro⟩, step61886⟩, step61887⟩, True.intro⟩, True.intro⟩, step61888⟩, step61889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61890 : Forces 14 118 12 [1,3,0,9,0,10,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step61891 : Forces 14 118 12 [1,3,11,9,0,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107240 : Forces 14 118 13 [1,3,0,9,11,10,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step107241 : Forces 14 118 13 [1,3,12,9,11,10,0,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step146723 : Forces 14 118 14 [1,3,0,9,11,10,12,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146724 : Forces 14 118 14 [1,3,13,9,11,10,12,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step146725 : Forces 14 118 14 [1,3,0,9,11,10,12,6,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146726 : Forces 14 118 14 [1,3,0,9,11,10,12,6,8,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107242 : Forces 14 118 13 [1,3,0,9,11,10,12,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146725⟩, step146726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107243 : Forces 14 118 13 [1,3,0,9,11,10,0,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step146727 : Forces 14 118 14 [1,3,0,9,11,10,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146728 : Forces 14 118 14 [1,3,13,9,11,10,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146729 : Forces 14 118 14 [1,3,0,9,11,10,13,6,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step146730 : Forces 14 118 14 [1,3,0,9,11,10,0,6,8,13,12,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step107244 : Forces 14 118 13 [1,3,0,9,11,10,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146729⟩, True.intro⟩, True.intro⟩, step146730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61892 : Forces 14 118 12 [1,3,0,9,11,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107242⟩, True.intro⟩, True.intro⟩, step107243⟩, step107244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107245 : Forces 14 118 13 [1,3,0,9,0,10,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107246 : Forces 14 118 13 [1,3,12,9,0,10,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step107247 : Forces 14 118 13 [1,3,0,9,12,10,11,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step146731 : Forces 14 118 14 [1,3,0,9,0,10,11,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146732 : Forces 14 118 14 [1,3,13,9,0,10,11,6,8,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step146733 : Forces 14 118 14 [1,3,0,9,13,10,11,6,8,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146734 : Forces 14 118 14 [1,3,0,9,0,10,11,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107248 : Forces 14 118 13 [1,3,0,9,0,10,11,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146732⟩, True.intro⟩, step146733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107249 : Forces 14 118 13 [1,3,0,9,0,10,11,6,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61893 : Forces 14 118 12 [1,3,0,9,0,10,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107246⟩, True.intro⟩, step107247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107248⟩, step107249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107250 : Forces 14 118 13 [1,3,0,9,0,10,0,6,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107251 : Forces 14 118 13 [1,3,12,9,0,10,0,6,8,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step107252 : Forces 14 118 13 [1,3,0,9,12,10,0,6,8,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step146735 : Forces 14 118 14 [1,3,0,9,0,10,12,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146736 : Forces 14 118 14 [1,3,13,9,0,10,12,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step146737 : Forces 14 118 14 [1,3,0,9,13,10,12,6,8,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step146738 : Forces 14 118 14 [1,3,0,9,0,10,12,6,8,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107253 : Forces 14 118 13 [1,3,0,9,0,10,12,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146736⟩, True.intro⟩, step146737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107254 : Forces 14 118 13 [1,3,0,9,0,10,0,6,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61894 : Forces 14 118 12 [1,3,0,9,0,10,0,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step107250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107251⟩, True.intro⟩, step107252⟩, True.intro⟩, step107253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107255 : Forces 14 118 13 [1,3,0,9,0,10,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107256 : Forces 14 118 13 [1,3,12,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146739 : Forces 14 118 14 [1,3,0,9,12,10,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146740 : Forces 14 118 14 [1,3,13,9,12,10,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step176829 : Forces 14 118 16 [1,3,0,9,12,10,13,6,8,0,11,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176830 : Forces 14 118 16 [1,3,15,9,12,10,13,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step176831 : Forces 14 118 16 [1,3,0,9,12,10,13,6,8,15,11,5,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step166675 : Forces 14 118 15 [1,3,0,9,12,10,13,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step176829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146741 : Forces 14 118 14 [1,3,0,9,12,10,13,6,8,0,11,5,2] [] Required := by
  refine advance 7 9 ?_ step166675
  decide +kernel

theorem step146742 : Forces 14 118 14 [1,3,0,9,12,10,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107257 : Forces 14 118 13 [1,3,0,9,12,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146740⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146741⟩, True.intro⟩, True.intro⟩, step146742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107258 : Forces 14 118 13 [1,3,0,9,0,10,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107259 : Forces 14 118 13 [1,3,0,9,0,10,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61895 : Forces 14 118 12 [1,3,0,9,0,10,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107256⟩, True.intro⟩, step107257⟩, True.intro⟩, step107258⟩, True.intro⟩, True.intro⟩, step107259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32697 : Forces 14 118 11 [1,3,0,9,0,10,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61891⟩, True.intro⟩, step61892⟩, True.intro⟩, step61893⟩, True.intro⟩, True.intro⟩, step61894⟩, step61895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61896 : Forces 14 118 12 [1,3,0,9,0,0,10,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step61897 : Forces 14 118 12 [1,3,11,9,0,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107260 : Forces 14 118 13 [1,3,0,9,11,0,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step107261 : Forces 14 118 13 [1,3,12,9,11,0,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step146743 : Forces 14 118 14 [1,3,0,9,11,12,10,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146744 : Forces 14 118 14 [1,3,13,9,11,12,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146745 : Forces 14 118 14 [1,3,0,9,11,12,10,6,8,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146746 : Forces 14 118 14 [1,3,0,9,11,12,10,6,8,0,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step107262 : Forces 14 118 13 [1,3,0,9,11,12,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146745⟩, step146746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107263 : Forces 14 118 13 [1,3,0,9,11,0,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step146747 : Forces 14 118 14 [1,3,0,9,11,0,10,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146748 : Forces 14 118 14 [1,3,13,9,11,0,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146749 : Forces 14 118 14 [1,3,0,9,11,13,10,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step146750 : Forces 14 118 14 [1,3,0,9,11,0,10,6,8,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107264 : Forces 14 118 13 [1,3,0,9,11,0,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146748⟩, True.intro⟩, True.intro⟩, step146749⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61898 : Forces 14 118 12 [1,3,0,9,11,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107261⟩, True.intro⟩, True.intro⟩, step107262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107263⟩, step107264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107265 : Forces 14 118 13 [1,3,0,9,0,11,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107266 : Forces 14 118 13 [1,3,12,9,0,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step107267 : Forces 14 118 13 [1,3,0,9,12,11,10,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step146751 : Forces 14 118 14 [1,3,0,9,0,11,10,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146752 : Forces 14 118 14 [1,3,13,9,0,11,10,6,8,12,0,5,2] [] Required := by
  refine collision 0 4 7 10 26 ?_
  decide +kernel

theorem step146753 : Forces 14 118 14 [1,3,0,9,13,11,10,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step146754 : Forces 14 118 14 [1,3,0,9,0,11,10,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107268 : Forces 14 118 13 [1,3,0,9,0,11,10,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146752⟩, True.intro⟩, step146753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146755 : Forces 14 118 14 [1,3,0,9,0,11,10,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146756 : Forces 14 118 14 [1,3,13,9,0,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146757 : Forces 14 118 14 [1,3,0,9,13,11,10,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step146758 : Forces 14 118 14 [1,3,0,9,0,11,10,6,8,13,12,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step107269 : Forces 14 118 13 [1,3,0,9,0,11,10,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146756⟩, True.intro⟩, step146757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61899 : Forces 14 118 12 [1,3,0,9,0,11,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107266⟩, True.intro⟩, step107267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107268⟩, step107269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107270 : Forces 14 118 13 [1,3,0,9,0,0,10,6,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107271 : Forces 14 118 13 [1,3,12,9,0,0,10,6,8,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 25 ?_
  decide +kernel

theorem step146759 : Forces 14 118 14 [1,3,0,9,12,0,10,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146760 : Forces 14 118 14 [1,3,13,9,12,0,10,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step146761 : Forces 14 118 14 [1,3,0,9,12,13,10,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step146762 : Forces 14 118 14 [1,3,0,9,12,0,10,6,8,11,13,5,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step107272 : Forces 14 118 13 [1,3,0,9,12,0,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146760⟩, True.intro⟩, True.intro⟩, step146761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146763 : Forces 14 118 14 [1,3,0,9,0,12,10,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146764 : Forces 14 118 14 [1,3,13,9,0,12,10,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step146765 : Forces 14 118 14 [1,3,0,9,13,12,10,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step146766 : Forces 14 118 14 [1,3,0,9,0,12,10,6,8,11,13,5,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step107273 : Forces 14 118 13 [1,3,0,9,0,12,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146764⟩, True.intro⟩, step146765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107274 : Forces 14 118 13 [1,3,0,9,0,0,10,6,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61900 : Forces 14 118 12 [1,3,0,9,0,0,10,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step107270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107271⟩, True.intro⟩, step107272⟩, step107273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61901 : Forces 14 118 12 [1,3,0,9,0,0,10,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32698 : Forces 14 118 11 [1,3,0,9,0,0,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61897⟩, True.intro⟩, step61898⟩, step61899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61900⟩, step61901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61902 : Forces 14 118 12 [1,3,0,9,0,0,0,6,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a9a2394834518828c2),(2,p 0x1b356a2689e314824418820c2),(2,p 0xd5ac89e314a1c318818c2)] ?_
  decide +kernel

theorem step61903 : Forces 14 118 12 [1,3,11,9,0,0,0,6,8,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 24 ?_
  decide +kernel

theorem step61904 : Forces 14 118 12 [1,3,0,9,11,0,0,6,8,10,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x366ad435691ab415549314418834618830c2),(445,p 0x366ad4356916b4154c831431882c518828c2),(111,p 0x1b356a16b4954c731431882c518828c2),(111,p 0x1b356a16b49544731431882c518828c2)] ?_
  decide +kernel

theorem step107275 : Forces 14 118 13 [1,3,0,9,0,11,0,6,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107276 : Forces 14 118 13 [1,3,12,9,0,11,0,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 24 ?_
  decide +kernel

theorem step107277 : Forces 14 118 13 [1,3,0,9,12,11,0,6,8,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107278 : Forces 14 118 13 [1,3,0,9,0,11,12,6,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107279 : Forces 14 118 13 [1,3,0,9,0,11,0,6,8,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61905 : Forces 14 118 12 [1,3,0,9,0,11,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step107275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107276⟩, True.intro⟩, step107277⟩, True.intro⟩, step107278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107280 : Forces 14 118 13 [1,3,0,9,0,0,11,6,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step107281 : Forces 14 118 13 [1,3,12,9,0,0,11,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 7 10 24 ?_
  decide +kernel

theorem step146767 : Forces 14 118 14 [1,3,0,9,12,0,11,6,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step146768 : Forces 14 118 14 [1,3,13,9,12,0,11,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step146769 : Forces 14 118 14 [1,3,0,9,12,13,11,6,8,10,0,5,2] [] Required := by
  refine collision 5 7 7 10 24 ?_
  decide +kernel

theorem step146770 : Forces 14 118 14 [1,3,0,9,12,0,11,6,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107282 : Forces 14 118 13 [1,3,0,9,12,0,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step146767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146768⟩, True.intro⟩, True.intro⟩, step146769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146771 : Forces 14 118 14 [1,3,0,9,0,12,11,6,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146772 : Forces 14 118 14 [1,3,13,9,0,12,11,6,8,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step146773 : Forces 14 118 14 [1,3,0,9,13,12,11,6,8,10,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step146774 : Forces 14 118 14 [1,3,0,9,0,12,11,6,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107283 : Forces 14 118 13 [1,3,0,9,0,12,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step146771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146772⟩, True.intro⟩, step146773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107284 : Forces 14 118 13 [1,3,0,9,0,0,11,6,8,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61906 : Forces 14 118 12 [1,3,0,9,0,0,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step107280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107281⟩, True.intro⟩, step107282⟩, step107283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61907 : Forces 14 118 12 [1,3,0,9,0,0,0,6,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32699 : Forces 14 118 11 [1,3,0,9,0,0,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step61902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61903⟩, True.intro⟩, step61904⟩, step61905⟩, step61906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61908 : Forces 14 118 12 [1,3,0,9,0,0,0,6,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step61909 : Forces 14 118 12 [1,3,11,9,0,0,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step107285 : Forces 14 118 13 [1,3,0,9,11,0,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107286 : Forces 14 118 13 [1,3,12,9,11,0,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146775 : Forces 14 118 14 [1,3,0,9,11,12,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146776 : Forces 14 118 14 [1,3,13,9,11,12,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182680 : Forces 14 118 17 [1,3,0,9,11,12,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182681 : Forces 14 118 17 [1,3,16,9,11,12,13,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182682 : Forces 14 118 17 [1,3,0,9,11,12,13,6,8,16,10,5,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step176832 : Forces 14 118 16 [1,3,0,9,11,12,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166676 : Forces 14 118 15 [1,3,0,9,11,12,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176832
  decide +kernel

theorem step146777 : Forces 14 118 14 [1,3,0,9,11,12,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166676
  decide +kernel

theorem step146778 : Forces 14 118 14 [1,3,0,9,11,12,0,6,8,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step107287 : Forces 14 118 13 [1,3,0,9,11,12,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146777⟩, True.intro⟩, True.intro⟩, step146778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146779 : Forces 14 118 14 [1,3,0,9,11,0,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step146780 : Forces 14 118 14 [1,3,13,9,11,0,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182683 : Forces 14 118 17 [1,3,0,9,11,13,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182684 : Forces 14 118 17 [1,3,16,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step182685 : Forces 14 118 17 [1,3,0,9,11,13,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176833 : Forces 14 118 16 [1,3,0,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166677 : Forces 14 118 15 [1,3,0,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176833
  decide +kernel

theorem step146781 : Forces 14 118 14 [1,3,0,9,11,13,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166677
  decide +kernel

theorem step146782 : Forces 14 118 14 [1,3,0,9,11,0,12,6,8,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step107288 : Forces 14 118 13 [1,3,0,9,11,0,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146780⟩, True.intro⟩, True.intro⟩, step146781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107289 : Forces 14 118 13 [1,3,0,9,11,0,0,6,8,12,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step61910 : Forces 14 118 12 [1,3,0,9,11,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step107285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107286⟩, True.intro⟩, True.intro⟩, step107287⟩, step107288⟩, True.intro⟩, True.intro⟩, step107289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107290 : Forces 14 118 13 [1,3,0,9,0,11,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107291 : Forces 14 118 13 [1,3,12,9,0,11,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146783 : Forces 14 118 14 [1,3,0,9,12,11,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146784 : Forces 14 118 14 [1,3,13,9,12,11,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182686 : Forces 14 118 17 [1,3,0,9,12,11,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182687 : Forces 14 118 17 [1,3,16,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182688 : Forces 14 118 17 [1,3,0,9,12,11,13,6,8,16,10,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step176834 : Forces 14 118 16 [1,3,0,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166678 : Forces 14 118 15 [1,3,0,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176834
  decide +kernel

theorem step146785 : Forces 14 118 14 [1,3,0,9,12,11,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166678
  decide +kernel

theorem step146786 : Forces 14 118 14 [1,3,0,9,12,11,0,6,8,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step107292 : Forces 14 118 13 [1,3,0,9,12,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146785⟩, True.intro⟩, True.intro⟩, step146786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146787 : Forces 14 118 14 [1,3,0,9,0,11,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146788 : Forces 14 118 14 [1,3,13,9,0,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182689 : Forces 14 118 17 [1,3,0,9,13,11,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182690 : Forces 14 118 17 [1,3,16,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step182691 : Forces 14 118 17 [1,3,0,9,13,11,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176835 : Forces 14 118 16 [1,3,0,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182690⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182691⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166679 : Forces 14 118 15 [1,3,0,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176835
  decide +kernel

theorem step146789 : Forces 14 118 14 [1,3,0,9,13,11,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166679
  decide +kernel

theorem step146790 : Forces 14 118 14 [1,3,0,9,0,11,12,6,8,13,10,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step107293 : Forces 14 118 13 [1,3,0,9,0,11,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146788⟩, True.intro⟩, step146789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107294 : Forces 14 118 13 [1,3,0,9,0,11,0,6,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61911 : Forces 14 118 12 [1,3,0,9,0,11,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step107290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107291⟩, True.intro⟩, step107292⟩, True.intro⟩, step107293⟩, True.intro⟩, True.intro⟩, step107294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61912 : Forces 14 118 12 [1,3,0,9,0,0,11,6,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61913 : Forces 14 118 12 [1,3,0,9,0,0,0,6,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step32700 : Forces 14 118 11 [1,3,0,9,0,0,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step61908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61909⟩, True.intro⟩, step61910⟩, step61911⟩, step61912⟩, True.intro⟩, True.intro⟩, step61913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17514 : Forces 14 118 10 [1,3,0,9,0,0,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32695⟩, True.intro⟩, step32696⟩, step32697⟩, step32698⟩, True.intro⟩, True.intro⟩, step32699⟩, step32700⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
