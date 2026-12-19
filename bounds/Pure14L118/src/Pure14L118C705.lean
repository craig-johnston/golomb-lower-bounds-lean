import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10155 : Forces 14 118 9 [1,0,0,7,0,5,0,0,3,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc4472906962882),(2,p 0x1b6ca524aa641cc3c62904922082),(2,p 0x1b294a2688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step36516 : Forces 14 118 11 [1,8,0,7,0,5,0,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step36517 : Forces 14 118 11 [1,8,10,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(108,p 0x6db354932a9273131ca40c51862883142),(107,p 0x6db35492a992730f1ca40c51852882942),(538,p 0x1b6cc524aa649cc3c62903146),(537,p 0x1b64b524aa649cc3c62902946),(108,p 0xdaa52924d31ce61a3148)] ?_
  decide +kernel

theorem step36518 : Forces 14 118 11 [1,8,0,7,10,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(103,p 0x6db35492ea92730939449c83c618830c2),(103,p 0x6db35492ea92730939449c834618830c2),(103,p 0x6db35492ea92730939439c834618830c2),(516,p 0x6db35492ea92730839439c834518828c2),(103,p 0x6db35492a992730839439c834518828c2)] ?_
  decide +kernel

theorem step36519 : Forces 14 118 11 [1,8,0,7,0,5,10,0,3,0,0,4,2] [] Required := by
  refine priced 10004 [(71,p 0x6db3549365a0e29062649483c618830c2),(142,p 0x6db35492a520e250622394834518828c2),(851,p 0x6db31492a4a0e25061e39482c418820c2),(142,p 0x6d72949264a0e25061e314824418820c2),(142,p 0x6d52949264a0e21061a314824418820c2)] ?_
  decide +kernel

theorem step69253 : Forces 14 118 12 [1,8,0,7,0,5,0,10,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step69254 : Forces 14 118 12 [1,8,11,7,0,5,0,10,3,0,0,4,2] [] Required := by
  refine priced 9999 [(222,p 0x36d9aa48d520a94731320a40e51862883142),(667,p 0xdb66a9229482649cc3c62903146),(444,p 0x36a94a49320e61a3148)] ?_
  decide +kernel

theorem step69255 : Forces 14 118 12 [1,8,0,7,11,5,0,10,3,0,0,4,2] [] Required := by
  refine priced 10002 [(682,p 0x36d9aa48d520a94730939439c834618830c2),(227,p 0x6d529492639cc1c318818c2),(909,p 0x16b58739c18c6),(227,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step69256 : Forces 14 118 12 [1,8,0,7,0,5,11,10,3,0,0,4,2] [] Required := by
  refine priced 9996 [(270,p 0x36d9aa48d5205a8e29462649483c618830c2),(946,p 0xdb25a9229481e314824418820c2),(135,p 0x6d529491e314824418820c2)] ?_
  decide +kernel

theorem step69257 : Forces 14 118 12 [1,8,0,7,0,5,0,10,3,11,0,4,2] [] Required := by
  refine priced 9998 [(323,p 0x366ad435691ab41728e62a494834618830c2),(483,p 0x366ad435691ab41528e62231482c518828c2)] ?_
  decide +kernel

theorem step115638 : Forces 14 118 13 [1,8,0,7,0,5,0,10,3,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step168988 : Forces 14 118 15 [1,8,12,7,0,5,0,10,3,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step168989 : Forces 14 118 15 [1,8,12,7,14,5,0,10,3,0,11,4,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step168990 : Forces 14 118 15 [1,8,12,7,0,5,14,10,3,0,11,4,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step168991 : Forces 14 118 15 [1,8,12,7,0,5,0,10,3,14,11,4,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151523 : Forces 14 118 14 [1,8,12,7,0,5,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step168988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168989⟩, True.intro⟩, step168990⟩, True.intro⟩, True.intro⟩, step168991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115639 : Forces 14 118 13 [1,8,12,7,0,5,0,10,3,0,11,4,2] [] Required := by
  refine advance 7 9 ?_ step151523
  decide +kernel

theorem step115640 : Forces 14 118 13 [1,8,0,7,12,5,0,10,3,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step115641 : Forces 14 118 13 [1,8,0,7,0,5,12,10,3,0,11,4,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step115642 : Forces 14 118 13 [1,8,0,7,0,5,0,10,3,12,11,4,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step69258 : Forces 14 118 12 [1,8,0,7,0,5,0,10,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step115638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115639⟩, True.intro⟩, step115640⟩, True.intro⟩, step115641⟩, True.intro⟩, True.intro⟩, step115642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36520 : Forces 14 118 11 [1,8,0,7,0,5,0,10,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69254⟩, True.intro⟩, step69255⟩, True.intro⟩, step69256⟩, True.intro⟩, True.intro⟩, step69257⟩, step69258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36521 : Forces 14 118 11 [1,8,0,7,0,5,0,0,3,10,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad25d524e622394834518828c2),(167,p 0x6cd5a86ad25d524e61e314824418820c2)] ?_
  decide +kernel

theorem step69259 : Forces 14 118 12 [1,8,0,7,0,5,0,0,3,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step69260 : Forces 14 118 12 [1,8,11,7,0,5,0,0,3,0,10,4,2] [] Required := by
  refine priced 9999 [(312,p 0x1b35492a992730f1ca40c51852882942),(625,p 0x6cd524aa649cc3c62902946),(782,p 0x2a52924d31ce61a3148)] ?_
  decide +kernel

theorem step69261 : Forces 14 118 12 [1,8,0,7,11,5,0,0,3,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step69262 : Forces 14 118 12 [1,8,0,7,0,5,11,0,3,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step69263 : Forces 14 118 12 [1,8,0,7,0,5,0,11,3,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step69264 : Forces 14 118 12 [1,8,0,7,0,5,0,0,3,11,10,4,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36522 : Forces 14 118 11 [1,8,0,7,0,5,0,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step69259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69260⟩, True.intro⟩, step69261⟩, True.intro⟩, step69262⟩, step69263⟩, True.intro⟩, step69264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19337 : Forces 14 118 10 [1,8,0,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36517⟩, True.intro⟩, step36518⟩, True.intro⟩, step36519⟩, step36520⟩, True.intro⟩, step36521⟩, step36522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10156 : Forces 14 118 9 [1,8,0,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19337
  decide +kernel

theorem step10157 : Forces 14 118 9 [1,0,8,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(156,p 0xdb66a925d324e61e394818a3162882),(625,p 0xdb66a9255324e61e394818a3162882),(157,p 0xdb66a9255324e61a314814a3122082),(468,p 0x6d529492a992730d14a4122082)] ?_
  decide +kernel

theorem step10158 : Forces 14 118 9 [1,0,0,7,8,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9265524e612728739069a3082),(382,p 0xdb66a925d524e61272873906962882),(76,p 0xdb66a9255324e60e72873906962882),(229,p 0x6db35492a99273073945922082),(153,p 0x6db31492a99273073945922082),(382,p 0x36a94a4934c739848e1882),(76,p 0x36a94a4933c739848e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step10159 : Forces 14 118 9 [1,0,0,7,0,5,8,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(156,p 0xdb66a926cb41c520c4c929079a3082),(625,p 0xdb66a9254941c4a0c3c72906922082),(157,p 0xdb6629254941c4a0c3c72905922082),(156,p 0xdae52924c941c4a0c3c62904922082),(156,p 0xdaa52924c941c4a0c3452904922082)] ?_
  decide +kernel

theorem step10160 : Forces 14 118 9 [1,0,0,7,0,5,0,8,3,0,0,4,2] [] Required := by
  refine priced 73 [(3,p 0xdb66a9235483251cc4c929069a3082),(1,p 0xdb66a9235482a49cc44729069a3082),(3,p 0xdae529229482641cc3462904922082),(7,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step10161 : Forces 14 118 9 [1,0,0,7,0,5,0,0,3,8,0,4,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4baa49cc4472906962882),(1,p 0x6cd5a8aa641cc3c62904922082)] ?_
  decide +kernel

theorem step10162 : Forces 14 118 9 [1,0,0,7,0,5,0,0,3,0,8,4,2] [] Required := by
  refine priced 10004 [(33,p 0x6cd524dae51cc4c929079a3082),(492,p 0x6cd524ba649cc3c72906962882),(16,p 0x6cd524ba649cc3c72906922082),(492,p 0x6cd524aa649cc3c72906922082),(131,p 0x2678e730529438a1082),(328,p 0x98e738529438a1082),(131,p 0x4c739c38a1082),(754,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step4332 : Forces 14 118 8 [1,0,0,7,0,5,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step10155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10156⟩, step10157⟩, True.intro⟩, step10158⟩, True.intro⟩, step10159⟩, step10160⟩, True.intro⟩, step10161⟩, step10162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4333 : Forces 14 118 8 [1,0,0,0,7,5,0,0,3,0,0,4,2] [] Required := by
  refine priced 10002 [(267,p 0x1b6cd524daa51cc24e51e69a3082),(333,p 0x1b6cd524ba649cc24e51e69a3082),(200,p 0x1b6cd524ba649cc24e51e6922082),(133,p 0x1b5ca5249a239cc1ce51238e1882),(134,p 0x1b5ca52499e39cc1ce51238e1882),(133,p 0x3652944cf1ce61238e1882)] ?_
  decide +kernel

theorem step10163 : Forces 14 118 9 [1,0,0,0,0,5,7,0,3,0,0,4,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94838941889e6962882),(2,p 0x1b6ca524a92838841879a4922082),(2,p 0x3652944c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step36523 : Forces 14 118 11 [1,8,0,0,0,5,7,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step69265 : Forces 14 118 12 [1,8,10,0,0,5,7,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step69266 : Forces 14 118 12 [1,8,10,11,0,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 9997 [(201,p 0x36d9aa49729071483131ca40e51862883142),(671,p 0xdb66a9254941c4a0c3c72902946),(68,p 0x6d72d492a4a0e25061e3148),(335,p 0x6d72949264a0e25061e3148),(67,p 0x6d72949264a0e25061e2948)] ?_
  decide +kernel

theorem step69267 : Forces 14 118 12 [1,8,10,0,11,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 10004 [(167,p 0x36d9aa497290714830941478e41862083102),(333,p 0x36d9aa497290714830941478c41862083102),(167,p 0x36d9aa495290712830941478c41862083102),(1166,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step69268 : Forces 14 118 12 [1,8,10,0,0,5,7,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step69269 : Forces 14 118 12 [1,8,10,0,0,5,7,0,3,11,0,4,2] [] Required := by
  refine priced 10003 [(263,p 0x366ad435692e520e29062678c41862083102),(263,p 0x366ad435692e520e29062678c41852082902),(527,p 0x366ad435692a4a0e25061e68a41842082102)] ?_
  decide +kernel

theorem step69270 : Forces 14 118 12 [1,8,10,0,0,5,7,0,3,0,11,4,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a4a0e25062278c41842082102),(1,p 0x2a52924c841c6922106)] ?_
  decide +kernel

theorem step36524 : Forces 14 118 11 [1,8,10,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69266⟩, step69267⟩, True.intro⟩, True.intro⟩, step69268⟩, True.intro⟩, step69269⟩, step69270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36525 : Forces 14 118 11 [1,8,0,10,0,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 10004 [(71,p 0x6db3549365a0e29062649483c618830c2),(142,p 0x6db35492a520e250622394834518828c2),(851,p 0x6db31492a4a0e25061e39482c418820c2),(142,p 0x6d72949264a0e25061e314824418820c2),(142,p 0x6d52949264a0e21061a314824418820c2)] ?_
  decide +kernel

theorem step36526 : Forces 14 118 11 [1,8,0,0,10,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 5002 [(326,p 0x6db35492e520e250612828f34518828c2),(109,p 0x6db35492a4a0e250612828f34518828c2),(217,p 0x6d529491284091c318818c2)] ?_
  decide +kernel

theorem step36527 : Forces 14 118 11 [1,8,0,0,0,5,7,10,3,0,0,4,2] [] Required := by
  refine priced 10004 [(323,p 0x6db35491aa40b51c528c4d334618830c2),(322,p 0x1b64b52452903cd24418820c2),(430,p 0x1b5cb52452903cd24418820c2),(538,p 0xdaa52923491c318818c2),(107,p 0xb5ac2108)] ?_
  decide +kernel

theorem step36528 : Forces 14 118 11 [1,8,0,0,0,5,7,0,3,10,0,4,2] [] Required := by
  refine priced 10002 [(353,p 0x6cd5a86ad25ca41c520c4cf34618830c2),(118,p 0x6cd5a86ad254a41c4a0c3cf2c518828c2),(588,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(117,p 0xb5ac42103491c318818c2),(236,p 0x529418c6)] ?_
  decide +kernel

theorem step36529 : Forces 14 118 11 [1,8,0,0,0,5,7,0,3,0,10,4,2] [] Required := by
  refine priced 10003 [(263,p 0x366a9254941c4a0c4cf2c418820c2),(790,p 0x366a9254941c4a0c3cf2c418820c2),(526,p 0xa5284a103491c318818c2),(1053,p 0x842059218c6)] ?_
  decide +kernel

theorem step19338 : Forces 14 118 10 [1,8,0,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36524⟩, step36525⟩, step36526⟩, True.intro⟩, True.intro⟩, step36527⟩, True.intro⟩, step36528⟩, step36529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10164 : Forces 14 118 9 [1,8,0,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step19338
  decide +kernel

theorem step10165 : Forces 14 118 9 [1,0,8,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 25 [(1,p 0xdb66a925ca41c520c4cf1c831a3082),(1,p 0xdb66a9254941c4a0c3cd1483122082),(2,p 0x6d5294926420e34910830e1882)] ?_
  decide +kernel

theorem step10166 : Forces 14 118 9 [1,0,0,8,0,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(156,p 0xdb66a926cb41c520c4c929079a3082),(625,p 0xdb66a9254941c4a0c3c72906922082),(157,p 0xdb6629254941c4a0c3c72905922082),(156,p 0xdae52924c941c4a0c3c62904922082),(156,p 0xdaa52924c941c4a0c3452904922082)] ?_
  decide +kernel

theorem step10167 : Forces 14 118 9 [1,0,0,0,8,5,7,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(76,p 0xdb66a9264a41c4a0c25051e69a3082),(382,p 0xdb66a925ca41c4a0c25051e6962882),(76,p 0x6db35492a4a0e25061e6962882),(229,p 0x6db35492a4a0e25061a5922082),(153,p 0x6db31492a4a0e25061a5922082),(382,p 0x36a94a49325071648e1882),(76,p 0xdaa529225081248e1882),(725,p 0xa1082)] ?_
  decide +kernel

theorem step10168 : Forces 14 118 9 [1,0,0,0,0,5,7,8,3,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c89e6962882),(2,p 0x36d94a48a52079a4922082),(2,p 0x6ca52869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10169 : Forces 14 118 9 [1,0,0,0,0,5,7,0,3,8,0,4,2] [] Required := by
  refine priced 10000 [(843,p 0xd9ab50d5a4b94838941889e6962882),(121,p 0xd9ab50d5a4b9483894187964922082),(120,p 0x6ad64c841c69238e1882)] ?_
  decide +kernel

theorem step10170 : Forces 14 118 9 [1,0,0,0,0,5,7,0,3,0,8,4,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step4334 : Forces 14 118 8 [1,0,0,0,0,5,7,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step10163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10164⟩, step10165⟩, step10166⟩, step10167⟩, True.intro⟩, True.intro⟩, step10168⟩, True.intro⟩, step10169⟩, step10170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4335 : Forces 14 118 8 [1,0,0,0,0,5,0,7,3,0,0,4,2] [] Required := by
  refine priced 9999 [(276,p 0x1b6cd5246a9054a3989a269a3082),(277,p 0x1b6cd5246a9054a39899e69a3082),(230,p 0x1b6cb52452904c939879a4922082),(231,p 0xdaa529244839869248e1882),(184,p 0x36529444739869238e1882),(507,p 0x2d6b1238a1082)] ?_
  decide +kernel

theorem step4336 : Forces 14 118 8 [1,0,0,0,0,5,0,0,3,7,0,4,2] [] Required := by
  refine priced 10001 [(123,p 0x1b356a1ab49754a39889e6962882),(679,p 0x1b356a1ab49754939889e6962882),(124,p 0x1b356a1ab49754939889a4922082),(62,p 0x1b356a1ab4954c939879a4922082),(61,p 0x1ab59344739869238e1882)] ?_
  decide +kernel

theorem step4337 : Forces 14 118 8 [1,0,0,0,0,5,0,0,3,0,7,4,2] [] Required := by
  refine priced 9 [(1,p 0xd9aa4954c939879a6922082),(1,p 0x133c739869238a1082)] ?_
  decide +kernel

theorem step4338 : Forces 14 118 8 [1,0,0,0,0,0,5,0,3,0,0,4,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49729072689e6962882),(2,p 0x36d94a49525072279a4922082),(2,p 0xd94a51321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step19339 : Forces 14 118 10 [1,7,0,0,0,0,5,0,3,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step36530 : Forces 14 118 11 [1,7,9,0,0,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step36531 : Forces 14 118 11 [1,7,9,10,0,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step69271 : Forces 14 118 12 [1,7,9,0,10,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step69272 : Forces 14 118 12 [1,7,9,11,10,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(247,p 0xdb66a9254a41c99062873103186),(123,p 0xdb66a9254a41c98e62873103186),(371,p 0x6db35492a520e4c73143188),(123,p 0x6db35492a4a0e4c73143188),(741,p 0x36a94a49325071e398a)] ?_
  decide +kernel

theorem step69273 : Forces 14 118 12 [1,7,9,0,10,11,5,0,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step69274 : Forces 14 118 12 [1,7,9,0,10,0,5,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step69275 : Forces 14 118 12 [1,7,9,0,10,0,5,0,3,11,0,4,2] [] Required := by
  refine priced 10002 [(114,p 0x366ad435692e520e54931478c41852082902),(568,p 0x366ad435692e520e4c831478c41852082902),(113,p 0x366ad435692e520e4c831478a41852082902),(228,p 0x366ad435692a520e4c731458a41842082102)] ?_
  decide +kernel

theorem step69276 : Forces 14 118 12 [1,7,9,0,10,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36532 : Forces 14 118 11 [1,7,9,0,10,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69272⟩, True.intro⟩, step69273⟩, True.intro⟩, step69274⟩, True.intro⟩, step69275⟩, step69276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69277 : Forces 14 118 12 [1,7,9,0,0,10,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e25062278c41852082902),(2,p 0x6db29492a4a0e21061e68841842082102),(2,p 0xd94a51321071a2108)] ?_
  decide +kernel

theorem step69278 : Forces 14 118 12 [1,7,9,11,0,10,5,0,3,0,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step115643 : Forces 14 118 13 [1,7,9,0,11,10,5,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115644 : Forces 14 118 13 [1,7,9,12,11,10,5,0,3,0,0,4,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step115645 : Forces 14 118 13 [1,7,9,0,11,10,5,12,3,0,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step115646 : Forces 14 118 13 [1,7,9,0,11,10,5,0,3,12,0,4,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step115647 : Forces 14 118 13 [1,7,9,0,11,10,5,0,3,0,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step69279 : Forces 14 118 12 [1,7,9,0,11,10,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115645⟩, True.intro⟩, step115646⟩, step115647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69280 : Forces 14 118 12 [1,7,9,0,0,10,5,11,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step69281 : Forces 14 118 12 [1,7,9,0,0,10,5,0,3,11,0,4,2] [] Required := by
  refine priced 10003 [(128,p 0x366ad435692e520e29062678c41852082902),(641,p 0x366ad435692e520e25062278c41852082902),(257,p 0x366ad435692a520e25061e68841842082102)] ?_
  decide +kernel

theorem step69282 : Forces 14 118 12 [1,7,9,0,0,10,5,0,3,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step36533 : Forces 14 118 11 [1,7,9,0,0,10,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69278⟩, step69279⟩, True.intro⟩, True.intro⟩, step69280⟩, True.intro⟩, step69281⟩, step69282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36534 : Forces 14 118 11 [1,7,9,0,0,0,5,10,3,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6db354916a40a51caa678c41852082902),(2,p 0x6d529491e5922106)] ?_
  decide +kernel

theorem step36535 : Forces 14 118 11 [1,7,9,0,0,0,5,0,3,10,0,4,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25ca41c9a278c41852082902),(172,p 0x6cd5a86ad254a41c9a268a41842082102)] ?_
  decide +kernel

theorem step36536 : Forces 14 118 11 [1,7,9,0,0,0,5,0,3,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19340 : Forces 14 118 10 [1,7,9,0,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36531⟩, step36532⟩, step36533⟩, True.intro⟩, step36534⟩, True.intro⟩, step36535⟩, step36536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36537 : Forces 14 118 11 [1,7,0,9,0,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36538 : Forces 14 118 11 [1,7,10,9,0,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 73 [(1,p 0x6db35492e520e4cf1ca40c51852882942),(4,p 0x6db35492a520e4cf1ca40c51852882942),(1,p 0x1b6cd524a9483933c52902946),(6,p 0xdaa52924c941c79a2948)] ?_
  decide +kernel

theorem step36539 : Forces 14 118 11 [1,7,0,9,10,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(536,p 0x6db35492e520e4c9314398834518828c2),(178,p 0x6db35492e520e4c8314398834518828c2),(179,p 0x6db35492a520e4c8314398834518828c2),(178,p 0x36a94a49325071e318a24418820c2)] ?_
  decide +kernel

theorem step69283 : Forces 14 118 12 [1,7,0,9,0,10,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step69284 : Forces 14 118 12 [1,7,11,9,0,10,5,0,3,0,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x36d9aa495290712830f1ca40a51852882942),(1,p 0x6d72949264a0e21061e2948),(1,p 0x36a94a49325071a2948)] ?_
  decide +kernel

theorem step69285 : Forces 14 118 12 [1,7,0,9,11,10,5,0,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524a9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step69286 : Forces 14 118 12 [1,7,0,9,0,10,5,11,3,0,0,4,2] [] Required := by
  refine priced 5000 [(86,p 0x36d9aa48d5206a8e2d462649483c618830c2),(259,p 0x1b6cd524529029472239482c418820c2),(172,p 0x6d529491e294824418820c2),(259,p 0x6d529491a294824318818c2)] ?_
  decide +kernel

theorem step69287 : Forces 14 118 12 [1,7,0,9,0,10,5,0,3,11,0,4,2] [] Required := by
  refine priced 10002 [(156,p 0x366ad435692e520e290626394834518828c2),(625,p 0x366ad435692a520e29061e394834518828c2),(313,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step69288 : Forces 14 118 12 [1,7,0,9,0,10,5,0,3,0,11,4,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step36540 : Forces 14 118 11 [1,7,0,9,0,10,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69284⟩, True.intro⟩, step69285⟩, True.intro⟩, True.intro⟩, step69286⟩, True.intro⟩, step69287⟩, step69288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36541 : Forces 14 118 11 [1,7,0,9,0,0,5,10,3,0,0,4,2] [] Required := by
  refine priced 10000 [(476,p 0x6db35491aa40d51caa649483c618830c2),(953,p 0x6d529491e294a24318818c2)] ?_
  decide +kernel

theorem step36542 : Forces 14 118 11 [1,7,0,9,0,0,5,0,3,10,0,4,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a86ad25ca41caa2394834518828c2),(527,p 0x6cd5a86ad254a41c99e31482c518828c2)] ?_
  decide +kernel

theorem step69289 : Forces 14 118 12 [1,7,0,9,0,0,5,0,3,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step69290 : Forces 14 118 12 [1,7,11,9,0,0,5,0,3,0,10,4,2] [] Required := by
  refine priced 10000 [(909,p 0x1b35492a4a0e4cf1ca40a51852882942),(455,p 0x2a52924c941c79a2948),(454,p 0xa94a49325071e294a)] ?_
  decide +kernel

theorem step69291 : Forces 14 118 12 [1,7,0,9,11,0,5,0,3,0,10,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c831439882c518828c2),(455,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step69292 : Forces 14 118 12 [1,7,0,9,0,11,5,0,3,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step69293 : Forces 14 118 12 [1,7,0,9,0,0,5,11,3,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step69294 : Forces 14 118 12 [1,7,0,9,0,0,5,0,3,11,10,4,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36543 : Forces 14 118 11 [1,7,0,9,0,0,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step69289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69290⟩, True.intro⟩, step69291⟩, step69292⟩, True.intro⟩, step69293⟩, True.intro⟩, step69294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19341 : Forces 14 118 10 [1,7,0,9,0,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36538⟩, True.intro⟩, step36539⟩, step36540⟩, True.intro⟩, step36541⟩, True.intro⟩, step36542⟩, step36543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36544 : Forces 14 118 11 [1,7,0,0,9,0,5,0,3,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step69295 : Forces 14 118 12 [1,7,10,0,9,0,5,0,3,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step69296 : Forces 14 118 12 [1,7,10,11,9,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(247,p 0xdb66a9254a41c99062873103186),(123,p 0xdb66a9254a41c98e62873103186),(371,p 0x6db35492a520e4c73143188),(123,p 0x6db35492a4a0e4c73143188),(741,p 0x36a94a49325071e398a)] ?_
  decide +kernel

theorem step115648 : Forces 14 118 13 [1,7,10,0,9,11,5,0,3,0,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa497290712830841478c41852082902),(2,p 0x1b6ca524a92838841868841842082102),(2,p 0x3652944c841c2108)] ?_
  decide +kernel

theorem step115649 : Forces 14 118 13 [1,7,10,12,9,11,5,0,3,0,0,4,2] [] Required := by
  refine priced 10001 [(455,p 0x1b6cd524a9483894184a0a),(454,p 0x1b6cd524a948389418420a),(455,p 0x6d5294926420e)] ?_
  decide +kernel

theorem step115650 : Forces 14 118 13 [1,7,10,0,9,11,5,12,3,0,0,4,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step115651 : Forces 14 118 13 [1,7,10,0,9,11,5,0,3,12,0,4,2] [] Required := by
  refine priced 10001 [(556,p 0x1b356a1ab495290712830841478c41852082902),(555,p 0x1b356a1ab495290712830841468a41842082102)] ?_
  decide +kernel

theorem step115652 : Forces 14 118 13 [1,7,10,0,9,11,5,0,3,0,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step69297 : Forces 14 118 12 [1,7,10,0,9,11,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step115648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115650⟩, True.intro⟩, step115651⟩, step115652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69298 : Forces 14 118 12 [1,7,10,0,9,0,5,11,3,0,0,4,2] [] Required := by
  refine priced 9999 [(161,p 0x36d9aa48d5206a8e54a31478c41852082902),(162,p 0x36d9aa48b520528e4c931478c41852082902),(161,p 0x36d9aa48b520528e4c831478c41852082902),(161,p 0x36d9aa48a520528e4c831478c41852082902),(968,p 0x36a94a48f18c5162106)] ?_
  decide +kernel

theorem step69299 : Forces 14 118 12 [1,7,10,0,9,0,5,0,3,11,0,4,2] [] Required := by
  refine priced 10002 [(114,p 0x366ad435692e520e54931478c41852082902),(568,p 0x366ad435692e520e4c831478c41852082902),(113,p 0x366ad435692e520e4c831478a41852082902),(228,p 0x366ad435692a520e4c731458a41842082102)] ?_
  decide +kernel

theorem step69300 : Forces 14 118 12 [1,7,10,0,9,0,5,0,3,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step36545 : Forces 14 118 11 [1,7,10,0,9,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step69295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69296⟩, True.intro⟩, step69297⟩, True.intro⟩, step69298⟩, True.intro⟩, step69299⟩, step69300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36546 : Forces 14 118 11 [1,7,0,10,9,0,5,0,3,0,0,4,2] [] Required := by
  refine priced 10000 [(536,p 0x6db35492e520e4c9314398834518828c2),(178,p 0x6db35492e520e4c8314398834518828c2),(179,p 0x6db35492a520e4c8314398834518828c2),(178,p 0x36a94a49325071e318a24418820c2)] ?_
  decide +kernel

theorem step36547 : Forces 14 118 11 [1,7,0,0,9,10,5,0,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x6db35492a520e250612828f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step36548 : Forces 14 118 11 [1,7,0,0,9,0,5,10,3,0,0,4,2] [] Required := by
  refine priced 9998 [(658,p 0x6db354916a40a51c992628f34518828c2),(131,p 0x6db354916a40a51c990628d2c518828c2),(132,p 0x1b54a52478c628b24318818c2),(395,p 0x1b54a52478c628b1c318818c2),(131,p 0x6d529490c630b1c318818c2),(132,p 0x2d6b1218c6)] ?_
  decide +kernel

theorem step36549 : Forces 14 118 11 [1,7,0,0,9,0,5,0,3,10,0,4,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad25ca41c990628f34518828c2),(1,p 0x6cd5a86ad25ca41c990628d2c518828c2)] ?_
  decide +kernel

theorem step69301 : Forces 14 118 12 [1,7,0,0,9,0,5,0,3,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step115653 : Forces 14 118 13 [1,7,11,0,9,0,5,0,3,0,10,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step115654 : Forces 14 118 13 [1,7,11,12,9,0,5,0,3,0,10,4,2] [] Required := by
  refine priced 10001 [(909,p 0x1b35492a520e4c83143988),(455,p 0xa94a49325071e398a)] ?_
  decide +kernel

theorem step151524 : Forces 14 118 14 [1,7,11,0,9,12,5,0,3,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa497290712830841478c41852082902),(2,p 0x6ca524a92838841868841842082102),(2,p 0x52944c841c2108)] ?_
  decide +kernel

theorem step151525 : Forces 14 118 14 [1,7,11,13,9,12,5,0,3,0,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524a9483894184a0a)] ?_
  decide +kernel

theorem step151526 : Forces 14 118 14 [1,7,11,0,9,12,5,13,3,0,10,4,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step151527 : Forces 14 118 14 [1,7,11,0,9,12,5,0,3,13,10,4,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step115655 : Forces 14 118 13 [1,7,11,0,9,12,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step151524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step151525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151526⟩, True.intro⟩, step151527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115656 : Forces 14 118 13 [1,7,11,0,9,0,5,12,3,0,10,4,2] [] Required := by
  refine priced 10001 [(667,p 0xb94a48f18c5162106),(666,p 0x2e52921cc6162106),(1334,p 0x2a52921cc6162106),(1333,p 0xa94a4873182108),(667,p 0x14a5073182108)] ?_
  decide +kernel

theorem step115657 : Forces 14 118 13 [1,7,11,0,9,0,5,0,3,12,10,4,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c831478c41852082902),(2,p 0x2a4a0e44731468841842082102),(2,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step69302 : Forces 14 118 12 [1,7,11,0,9,0,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step115653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115654⟩, True.intro⟩, step115655⟩, True.intro⟩, step115656⟩, True.intro⟩, step115657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69303 : Forces 14 118 12 [1,7,0,11,9,0,5,0,3,0,10,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1b35492e520e4c931439882c518828c2),(645,p 0x1b35492a4a0e4c831439882c518828c2),(322,p 0xa94a49325071e318a24318818c2)] ?_
  decide +kernel

theorem step69304 : Forces 14 118 12 [1,7,0,0,9,11,5,0,3,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step69305 : Forces 14 118 12 [1,7,0,0,9,0,5,11,3,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step69306 : Forces 14 118 12 [1,7,0,0,9,0,5,0,3,11,10,4,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step36550 : Forces 14 118 11 [1,7,0,0,9,0,5,0,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step69301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69302⟩, step69303⟩, True.intro⟩, step69304⟩, True.intro⟩, step69305⟩, True.intro⟩, step69306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19342 : Forces 14 118 10 [1,7,0,0,9,0,5,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step36544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36545⟩, step36546⟩, True.intro⟩, step36547⟩, True.intro⟩, step36548⟩, True.intro⟩, step36549⟩, step36550⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
