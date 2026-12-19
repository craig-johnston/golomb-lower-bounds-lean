import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4490 : Forces 15 137 11 [1,3,0,6,0,9,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d524e622394834518828c2),(2,p 0x3aeae5a9255320e61e314824418820c2),(2,p 0xeaea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step4491 : Forces 15 137 11 [1,3,10,6,0,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d31492ea9273111ca40c51852882942),(2,p 0x3aeae5a9255320e61e3148),(2,p 0xeaea94a493447398314a)] ?_
  decide +kernel

theorem step4492 : Forces 15 137 11 [1,3,0,6,10,9,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 10001 [(115,p 0x1d75d39492ea94730939449c83c718838c2),(46,p 0x1d75d31492ea92730839439c834618830c2),(665,p 0x1d75d31492ea92730839439c834518828c2),(46,p 0x1d7572d492a992730839439c834518828c2),(22,p 0x1d7572d492a992730839439c82c518828c2),(46,p 0x1d7572d492a990730739439c82c518828c2)] ?_
  decide +kernel

theorem step9812 : Forces 15 137 12 [1,3,0,6,0,9,10,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250622394834518828c2),(2,p 0x1d7572d492a4a0e21061e314824418820c2),(2,p 0x3abaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step9813 : Forces 15 137 12 [1,3,11,6,0,9,10,0,8,0,0,0,5,2] [] Required := by
  refine priced 10002 [(37,p 0xebae9ca4972d0716831524a41051872883942),(224,p 0xebae9ca49729071483111ca40e51872883942),(1061,p 0x1d7572d492a4a0e21061e3148),(168,p 0x3abaa52924c841c314a)] ?_
  decide +kernel

theorem step9814 : Forces 15 137 12 [1,3,0,6,11,9,10,0,8,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xebae9ca49729071483094144a083c718838c2),(1,p 0x75d74c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step9815 : Forces 15 137 12 [1,3,0,6,0,9,10,11,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step9816 : Forces 15 137 12 [1,3,0,6,0,9,10,0,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step9817 : Forces 15 137 12 [1,3,0,6,0,9,10,0,8,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d31492e520e250622394834518828c2),(1,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18796 : Forces 15 137 13 [1,3,0,6,0,9,10,0,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18797 : Forces 15 137 13 [1,3,12,6,0,9,10,0,8,0,0,11,5,2] [] Required := by
  refine collision 2 4 11 14 18 ?_
  decide +kernel

theorem step18798 : Forces 15 137 13 [1,3,0,6,12,9,10,0,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step18799 : Forces 15 137 13 [1,3,0,6,0,9,10,12,8,0,0,11,5,2] [] Required := by
  refine priced 9996 [(333,p 0x3ae9aa48b520528e294626414834618830c2),(1000,p 0xeae5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step29302 : Forces 15 137 14 [1,3,0,6,0,9,10,0,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29303 : Forces 15 137 14 [1,3,13,6,0,9,10,0,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step29304 : Forces 15 137 14 [1,3,0,6,13,9,10,0,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step35697 : Forces 15 137 15 [1,3,0,6,0,9,10,13,8,12,0,11,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35698 : Forces 15 137 15 [1,3,14,6,0,9,10,13,8,12,0,11,5,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35699 : Forces 15 137 15 [1,3,0,6,14,9,10,13,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35700 : Forces 15 137 15 [1,3,0,6,0,9,10,13,8,12,14,11,5,2] [] Required := by
  refine collision 5 8 10 14 32 ?_
  decide +kernel

theorem step29305 : Forces 15 137 14 [1,3,0,6,0,9,10,13,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step35697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35698⟩, True.intro⟩, step35699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29306 : Forces 15 137 14 [1,3,0,6,0,9,10,0,8,12,13,11,5,2] [] Required := by
  refine priced 10002 [(294,p 0x2a520e25061e394834518828c2),(588,p 0x2a4a0e25061e394824418820c2),(589,p 0x2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step18800 : Forces 15 137 13 [1,3,0,6,0,9,10,0,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step29302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29303⟩, True.intro⟩, step29304⟩, True.intro⟩, True.intro⟩, step29305⟩, True.intro⟩, True.intro⟩, step29306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18801 : Forces 15 137 13 [1,3,0,6,0,9,10,0,8,0,12,11,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9818 : Forces 15 137 12 [1,3,0,6,0,9,10,0,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step18796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18797⟩, True.intro⟩, step18798⟩, True.intro⟩, True.intro⟩, step18799⟩, True.intro⟩, step18800⟩, step18801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4493 : Forces 15 137 11 [1,3,0,6,0,9,10,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9813⟩, True.intro⟩, step9814⟩, True.intro⟩, True.intro⟩, step9815⟩, True.intro⟩, step9816⟩, step9817⟩, step9818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9819 : Forces 15 137 12 [1,3,0,6,0,9,0,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e622394834518828c2),(2,p 0x1d7572d4914a41320e61e314824418820c2),(2,p 0x3abaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step9820 : Forces 15 137 12 [1,3,11,6,0,9,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeaeb94a4911ce61a2948)] ?_
  decide +kernel

theorem step9821 : Forces 15 137 12 [1,3,0,6,11,9,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 10000 [(390,p 0xebae98a48b520a94730939441c834618830c2),(65,p 0xebae98a48b520a92730839439c834618830c2),(389,p 0xebae98a48b520a92730839439c834518828c2),(65,p 0x75d5cb52452904c839839ca34518828c2)] ?_
  decide +kernel

theorem step9822 : Forces 15 137 12 [1,3,0,6,0,9,11,10,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48c5205a8e294626494834618830c2),(833,p 0x3aeae5a9229481e314824418820c2),(278,p 0x3acae529229481e314824418820c2),(278,p 0xc6305294)] ?_
  decide +kernel

theorem step9823 : Forces 15 137 12 [1,3,0,6,0,9,0,10,8,11,0,0,5,2] [] Required := by
  refine priced 84 [(2,p 0xeba72d4396918b41728e626414834618830c2),(2,p 0xeba72d4396918b41528e626414834618830c2),(1,p 0x75d2d6a16b49320e61a314824418820c2),(5,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step9824 : Forces 15 137 12 [1,3,0,6,0,9,0,10,8,0,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9825 : Forces 15 137 12 [1,3,0,6,0,9,0,10,8,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4494 : Forces 15 137 11 [1,3,0,6,0,9,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9820⟩, True.intro⟩, step9821⟩, True.intro⟩, step9822⟩, True.intro⟩, True.intro⟩, step9823⟩, step9824⟩, step9825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9826 : Forces 15 137 12 [1,3,0,6,0,9,0,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d524e622394834518828c2),(2,p 0x1d74b5a85ad255320e61e314824418820c2),(2,p 0xe96b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step9827 : Forces 15 137 12 [1,3,11,6,0,9,0,0,8,10,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0xeae5ad44d11ce61a2948)] ?_
  decide +kernel

theorem step9828 : Forces 15 137 12 [1,3,0,6,11,9,0,0,8,10,0,0,5,2] [] Required := by
  refine priced 87 [(1,p 0xeba72d439692ea94730939449c83c718838c2),(1,p 0xeba72d431692ea92730839439c834618830c2),(5,p 0xeba72d431692ea92730839439c834518828c2),(1,p 0xeba6ad42d692aa92730839439c834518828c2)] ?_
  decide +kernel

theorem step18802 : Forces 15 137 13 [1,3,0,6,0,9,11,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e250622394834518828c2),(2,p 0xeba5ad42d692a4a0e21061e314824418820c2),(2,p 0x3a5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18803 : Forces 15 137 13 [1,3,12,6,0,9,11,0,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step18804 : Forces 15 137 13 [1,3,0,6,12,9,11,0,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step18805 : Forces 15 137 13 [1,3,0,6,0,9,11,12,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step18806 : Forces 15 137 13 [1,3,0,6,0,9,11,0,8,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x74e62c731431892e520e250622394834518828c2),(1,p 0x1d398b2a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step29307 : Forces 15 137 14 [1,3,0,6,0,9,11,0,8,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29308 : Forces 15 137 14 [1,3,13,6,0,9,11,0,8,10,0,12,5,2] [] Required := by
  refine collision 2 4 11 14 19 ?_
  decide +kernel

theorem step29309 : Forces 15 137 14 [1,3,0,6,13,9,11,0,8,10,0,12,5,2] [] Required := by
  refine collision 3 5 11 14 19 ?_
  decide +kernel

theorem step35701 : Forces 15 137 15 [1,3,0,6,0,9,11,13,8,10,0,12,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35702 : Forces 15 137 15 [1,3,14,6,0,9,11,13,8,10,0,12,5,2] [] Required := by
  refine collision 1 3 11 13 17 ?_
  decide +kernel

theorem step35703 : Forces 15 137 15 [1,3,0,6,14,9,11,13,8,10,0,12,5,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step35704 : Forces 15 137 15 [1,3,0,6,0,9,11,13,8,10,14,12,5,2] [] Required := by
  refine collision 5 8 10 14 33 ?_
  decide +kernel

theorem step29310 : Forces 15 137 14 [1,3,0,6,0,9,11,13,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step35701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35702⟩, True.intro⟩, step35703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29311 : Forces 15 137 14 [1,3,0,6,0,9,11,0,8,10,13,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18807 : Forces 15 137 13 [1,3,0,6,0,9,11,0,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step29307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29308⟩, True.intro⟩, step29309⟩, True.intro⟩, True.intro⟩, step29310⟩, True.intro⟩, True.intro⟩, step29311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9829 : Forces 15 137 12 [1,3,0,6,0,9,11,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18803⟩, True.intro⟩, step18804⟩, True.intro⟩, True.intro⟩, step18805⟩, True.intro⟩, True.intro⟩, step18806⟩, step18807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18808 : Forces 15 137 13 [1,3,0,6,0,9,0,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step18809 : Forces 15 137 13 [1,3,12,6,0,9,0,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step18810 : Forces 15 137 13 [1,3,0,6,12,9,0,11,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step18811 : Forces 15 137 13 [1,3,0,6,0,9,12,11,8,10,0,0,5,2] [] Required := by
  refine priced 84 [(4,p 0x3ae9cb50e5a462d02d6726414834618830c2),(3,p 0xeb65ad42d691a314824418820c2),(3,p 0x7592d6a1a314824418820c2)] ?_
  decide +kernel

theorem step18812 : Forces 15 137 13 [1,3,0,6,0,9,0,11,8,10,12,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a7316398a18c49524e622394834518828c2),(1,p 0xe9cc59320e61e314824418820c2)] ?_
  decide +kernel

theorem step18813 : Forces 15 137 13 [1,3,0,6,0,9,0,11,8,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step9830 : Forces 15 137 12 [1,3,0,6,0,9,0,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step18808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18809⟩, True.intro⟩, step18810⟩, True.intro⟩, step18811⟩, True.intro⟩, True.intro⟩, True.intro⟩, step18812⟩, step18813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9831 : Forces 15 137 12 [1,3,0,6,0,9,0,0,8,10,11,0,5,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc58e62863125d524e622394834518828c2),(1,p 0x3a731655320e61e314824418820c2)] ?_
  decide +kernel

theorem step9832 : Forces 15 137 12 [1,3,0,6,0,9,0,0,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4495 : Forces 15 137 11 [1,3,0,6,0,9,0,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step9826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9827⟩, True.intro⟩, step9828⟩, True.intro⟩, step9829⟩, step9830⟩, True.intro⟩, True.intro⟩, step9831⟩, step9832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4496 : Forces 15 137 11 [1,3,0,6,0,9,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3a62925d524e622394834518828c2),(1,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step9833 : Forces 15 137 12 [1,3,0,6,0,9,0,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step9834 : Forces 15 137 12 [1,3,11,6,0,9,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 2 4 11 14 17 ?_
  decide +kernel

theorem step9835 : Forces 15 137 12 [1,3,0,6,11,9,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step18814 : Forces 15 137 13 [1,3,0,6,0,9,11,0,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18815 : Forces 15 137 13 [1,3,12,6,0,9,11,0,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18816 : Forces 15 137 13 [1,3,0,6,12,9,11,0,8,0,0,10,5,2] [] Required := by
  refine priced 10001 [(323,p 0x3ae9ca497290714830941442083c618830c2),(322,p 0x3ae9ca4972907148309414420834618830c2),(323,p 0xeae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step18817 : Forces 15 137 13 [1,3,0,6,0,9,11,12,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step18818 : Forces 15 137 13 [1,3,0,6,0,9,11,0,8,12,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step18819 : Forces 15 137 13 [1,3,0,6,0,9,11,0,8,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d31492e520e250622394834518828c2),(1,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step9836 : Forces 15 137 12 [1,3,0,6,0,9,11,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18815⟩, True.intro⟩, step18816⟩, True.intro⟩, True.intro⟩, step18817⟩, True.intro⟩, step18818⟩, step18819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18820 : Forces 15 137 13 [1,3,0,6,0,9,0,11,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a41524e622394834518828c2),(2,p 0x7572d4914a41320e61e314824418820c2),(2,p 0xbaa5292447398314a1c318818c2)] ?_
  decide +kernel

theorem step18821 : Forces 15 137 13 [1,3,12,6,0,9,0,11,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18822 : Forces 15 137 13 [1,3,0,6,12,9,0,11,8,0,0,10,5,2] [] Required := by
  refine priced 99 [(3,p 0x3ae9ca48c520a94730939449c834618830c2),(2,p 0x3ae9ca48c520a92730939441c834618830c2),(4,p 0x3ac96a48a520992730739439c82c518828c2),(1,p 0x1754a52439ce1c318818c2)] ?_
  decide +kernel

theorem step29312 : Forces 15 137 14 [1,3,0,6,0,9,12,11,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d74c5245a90294722394834518828c2),(2,p 0xeae5a9229481e314824418820c2),(2,p 0x1754a524314a1c318818c2)] ?_
  decide +kernel

theorem step29313 : Forces 15 137 14 [1,3,13,6,0,9,12,11,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29314 : Forces 15 137 14 [1,3,0,6,13,9,12,11,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29315 : Forces 15 137 14 [1,3,0,6,0,9,12,11,8,13,0,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29316 : Forces 15 137 14 [1,3,0,6,0,9,12,11,8,0,13,10,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step18823 : Forces 15 137 13 [1,3,0,6,0,9,12,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step29312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29313⟩, True.intro⟩, step29314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29315⟩, step29316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29317 : Forces 15 137 14 [1,3,0,6,0,9,0,11,8,12,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29318 : Forces 15 137 14 [1,3,13,6,0,9,0,11,8,12,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29319 : Forces 15 137 14 [1,3,0,6,13,9,0,11,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step35705 : Forces 15 137 15 [1,3,0,6,0,9,13,11,8,12,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35706 : Forces 15 137 15 [1,3,14,6,0,9,13,11,8,12,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35707 : Forces 15 137 15 [1,3,0,6,14,9,13,11,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step35708 : Forces 15 137 15 [1,3,0,6,0,9,13,11,8,12,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step29320 : Forces 15 137 14 [1,3,0,6,0,9,13,11,8,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step35705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35706⟩, True.intro⟩, step35707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29321 : Forces 15 137 14 [1,3,0,6,0,9,0,11,8,12,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18824 : Forces 15 137 13 [1,3,0,6,0,9,0,11,8,12,0,10,5,2] [] Required := by
  refine splitGap ?_ step29317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29318⟩, True.intro⟩, step29319⟩, True.intro⟩, step29320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18825 : Forces 15 137 13 [1,3,0,6,0,9,0,11,8,0,12,10,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d314916a41524e622394834518828c2),(1,p 0x172d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step9837 : Forces 15 137 12 [1,3,0,6,0,9,0,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step18820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18821⟩, True.intro⟩, step18822⟩, True.intro⟩, step18823⟩, True.intro⟩, True.intro⟩, step18824⟩, step18825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18826 : Forces 15 137 13 [1,3,0,6,0,9,0,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25d524e622394834518828c2),(2,p 0x74b5a85ad255320e61e314824418820c2),(2,p 0x16b593447398314a1c318818c2)] ?_
  decide +kernel

theorem step18827 : Forces 15 137 13 [1,3,12,6,0,9,0,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step18828 : Forces 15 137 13 [1,3,0,6,12,9,0,0,8,11,0,10,5,2] [] Required := by
  refine priced 102 [(7,p 0x3a72d439692ea94730939441c834618830c2),(1,p 0x3a72d431692aa92730739439c834618830c2),(1,p 0xb5ac99e39cc24418820c2)] ?_
  decide +kernel

theorem step29322 : Forces 15 137 14 [1,3,0,6,0,9,12,0,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step29323 : Forces 15 137 14 [1,3,13,6,0,9,12,0,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29324 : Forces 15 137 14 [1,3,0,6,13,9,12,0,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step29325 : Forces 15 137 14 [1,3,0,6,0,9,12,13,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29326 : Forces 15 137 14 [1,3,0,6,0,9,12,0,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step18829 : Forces 15 137 13 [1,3,0,6,0,9,12,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step29322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29323⟩, True.intro⟩, step29324⟩, True.intro⟩, True.intro⟩, step29325⟩, True.intro⟩, True.intro⟩, step29326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29327 : Forces 15 137 14 [1,3,0,6,0,9,0,12,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step29328 : Forces 15 137 14 [1,3,13,6,0,9,0,12,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step29329 : Forces 15 137 14 [1,3,0,6,13,9,0,12,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step35709 : Forces 15 137 15 [1,3,0,6,0,9,13,12,8,11,0,10,5,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35710 : Forces 15 137 15 [1,3,14,6,0,9,13,12,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step35711 : Forces 15 137 15 [1,3,0,6,14,9,13,12,8,11,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step35712 : Forces 15 137 15 [1,3,0,6,0,9,13,12,8,11,14,10,5,2] [] Required := by
  refine collision 7 10 10 14 31 ?_
  decide +kernel

theorem step29330 : Forces 15 137 14 [1,3,0,6,0,9,13,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step35709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35710⟩, True.intro⟩, step35711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29331 : Forces 15 137 14 [1,3,0,6,0,9,0,12,8,11,13,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step18830 : Forces 15 137 13 [1,3,0,6,0,9,0,12,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step29327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29328⟩, True.intro⟩, step29329⟩, True.intro⟩, step29330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18831 : Forces 15 137 13 [1,3,0,6,0,9,0,0,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step9838 : Forces 15 137 12 [1,3,0,6,0,9,0,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step18826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18827⟩, True.intro⟩, step18828⟩, True.intro⟩, step18829⟩, step18830⟩, True.intro⟩, True.intro⟩, step18831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9839 : Forces 15 137 12 [1,3,0,6,0,9,0,0,8,0,11,10,5,2] [] Required := by
  refine priced 9997 [(222,p 0x3a72925d524e626394834618830c2),(222,p 0x3a72925d324e62239482c518828c2),(889,p 0x2e5a9255320e61e314824418820c2),(223,p 0x44739c294a)] ?_
  decide +kernel

theorem step4497 : Forces 15 137 11 [1,3,0,6,0,9,0,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step9833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9834⟩, True.intro⟩, step9835⟩, True.intro⟩, step9836⟩, step9837⟩, True.intro⟩, step9838⟩, step9839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2214 : Forces 15 137 10 [1,3,0,6,0,9,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4491⟩, True.intro⟩, step4492⟩, True.intro⟩, step4493⟩, step4494⟩, True.intro⟩, step4495⟩, step4496⟩, step4497⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
